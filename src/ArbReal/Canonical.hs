module ArbReal.Canonical (Canonical, canonical) where

import Control.Monad (foldM)
import Data.Complex (Complex((:+)))
import qualified Data.IntMap.Strict as IM
import qualified Data.IntSet as IS
import qualified Data.List as L
import qualified Data.Map.Lazy as Lazy
import qualified Data.Map.Strict as M

import ArbReal.Algebraic (differentiate, rationalKernel)
import ArbReal.Bounds (bounds, enclose)
import ArbReal.Field (Field, basis, independentPowers, normal, tower)
import qualified ArbReal.Interval as I
import ArbReal.Linear (integral, kernel)
import ArbReal.NumberField (numberField)
import ArbReal.Polynomial
import ArbReal.Tower

newtype Canonical = Canonical (Complex Component) deriving (Eq, Show)

instance Ord Canonical where
  compare (Canonical (a :+ b)) (Canonical (c :+ d)) = compare (a,b) (c,d)

-- Exponents are ordered by the value variable X, then the active coordinates.
data Component = Component [(Int,Generator)] [Int] (M.Map [Integer] Integer) [Ordering]
  deriving (Eq, Ord, Show)

canonical :: Field -> [Complex Fraction] -> [Canonical]
canonical field zs = map (Canonical . fmap (keys M.!)) zs
  where
    keys = Lazy.fromList [(v,component v) | x :+ y <- zs, v <- [x,y]]
    t = tower field
    ds = IM.fromList [(fst (IM.findMin d),d) | d <- basis field]
    freeReal j = IM.member j ds && case t IM.! j of
      Cis _ -> False
      _ -> True
    coordinate j = case t IM.! j of
      Cis _ -> sine j
      _ -> variable j

    component raw
      | Just q <- asRational x = univariate [-q,1]
      | Just (s,n) <- angleOrder t x = univariate (rescale 0 s (realCyclotomic n))
      | all freeReal js, Just p <- linearForm js x = finish js p
      | null active =
          let (a,b,y) = splitAffine x
          in univariate (rescale a b (fst (numberField t [y])))
      | [j] <- active, Cis _ <- t IM.! j, Just q <- ratioOf x (sine j) =
          finish [j] [([1,0],1),([0,1],-q)]
      | [j] <- active, Cis _ <- t IM.! j, Just q <- ratioOf x (cosine j) =
          finish [j] [([2,0],1),([0,2],q*q),([0,0],-q*q)]
      | otherwise = finish active (search 1)
      where
        x = reduceFraction raw
        js = IS.toAscList (variables x)
        relevant = IM.filter (\d -> not (isZero t (differentiate d x))) ds
        active = IM.keys relevant
        values = x : map coordinate active
        univariate = finish [] . zip (map (:[]) [0..])
        finish ids terms =
          let p = primitive terms
          in Component (support t ids) ids p (thom t x (map coordinate ids) p)

        -- The kernel ideal has height one. At its first nonempty degree
        -- every relation is a scalar multiple of the irreducible generator.
        search degree =
          let powers = monomials (length values) degree
              row = map (productOf values) powers
              relationsAtDegree
                | independentPowers field js = formalKernel field values degree powers
                | otherwise = rationalKernel t (IM.elems relevant) (length row) [row]
          in case relationsAtDegree of
            [] -> search (degree+1)
            cs:_ -> zip powers cs

support :: Tower -> [Int] -> [(Int,Generator)]
support t = IM.toAscList . L.foldl' visit IM.empty
  where
    visit seen j
      | IM.member j seen = seen
      | otherwise =
          let g = t IM.! j
          in IS.foldl' visit (IM.insert j g seen) (dependencies g)
    dependencies CirclePi = IS.empty
    dependencies (Exponential x) = variables x
    dependencies (Cis x) = variables x
    dependencies (Logarithm x) = variables x
    dependencies (TwiceAtan x) = variables x
    dependencies (Root x) = variables x

productOf :: [Fraction] -> [Integer] -> Fraction
productOf xs ks = L.foldl' (.*.) (rational 1) (zipWith power xs ks)

monomials :: Int -> Integer -> [[Integer]]
monomials 0 _ = [[]]
monomials n d = [k:ks | k <- [0..d], ks <- monomials (n-1) (d-k)]

-- Over independent powers we can clear denominators once and compare each
-- Gaussian coefficient, avoiding differentiation of the monomial matrix.
formalKernel :: Field -> [Fraction] -> Integer -> [[Integer]] -> [[Rational]]
formalKernel field xs d powers = kernel (length powers) (rows (map clear powers))
  where
    clear es = numeratorP (normal field (productOf nums es .*. productOf dens (map (d-) es)))
    nums = map (fromPoly . numeratorP) xs
    dens = map (fromPoly . denominatorP) xs
    rows ps = case [k | P k _ <- ps] of
      [] -> [[a | C (a :+ _) <- ps], [b | C (_ :+ b) <- ps]]
      ks -> let ms = map (coefficients (maximum ks)) ps
            in concat [rows [M.findWithDefault (C (0 :+ 0)) e m | m <- ms]
                      | e <- M.keys (M.unions ms)]

-- For x = a + b*y substitute (X-a)/b in the minimal polynomial of y.
rescale :: Rational -> Rational -> [Integer] -> [Rational]
rescale 0 1 = map fromInteger
rescale a b = foldr step []
  where
    step c cs = zipWith (+) (fromInteger c : map (/b) cs) (map (* (-a/b)) cs ++ [0])

primitive :: [([Integer],Rational)] -> M.Map [Integer] Integer
primitive terms = M.fromAscList (zip ks (map (`quot` g) cs))
  where
    (ks,qs) = unzip (M.toAscList (M.filter (/= 0) (M.fromList terms)))
    cs = integral qs
    g = signum (last cs) * L.foldl' gcd 0 cs

-- For coprime N,D over the independent real coordinates, DX-N is irreducible.
linearForm :: [Int] -> Fraction -> Maybe [([Integer],Rational)]
linearForm ids x = (++) <$> terms 1 1 (denominatorP x) <*> terms 0 (-1) (numeratorP x)
  where
    terms k s = flatten IM.empty
      where
        flatten es (C (a :+ 0)) = Just [(k : [IM.findWithDefault 0 j es | j <- ids],s*a)]
        flatten _ C{} = Nothing
        flatten es (P j cs) = concat <$> traverse
          (\(e,c) -> flatten (IM.insert j e es) c) (M.toList cs)

-- Each proper derivative is nonzero at the root by irreducibility.
thom :: Tower -> Fraction -> [Fraction] -> M.Map [Integer] Integer -> [Ordering]
thom t x bs p
  | degree <= 1 = []
  | otherwise = refine 64
  where
    degree = fst (M.findMax coeffs)
    coeffs = M.fromListWith (.+.)
      [(k,rational (fromInteger a) .*. productOf bs es) | (k:es,a) <- M.toList p]
    row = [M.findWithDefault (rational 0) k coeffs | k <- [0..degree]]
    derivative ys = zipWith (.*.) (map rational [1..]) (drop 1 ys)
    signs = takeWhile ((> 1) . length) (drop 1 (iterate derivative row))
    refine bits =
      let env = bounds bits t
          test u cs = do
            let step a c = I.mul bits a u >>= \v -> enclose env c >>= I.add bits v
            I.I lo hi <- foldM step (I.I 0 0) (reverse cs)
            if lo > 0 then Just GT else if hi < 0 then Just LT else Nothing
      in case enclose env x >>= \u -> traverse (test u) signs of
        Nothing -> refine (2*bits)
        Just ss -> ss

-- Pair reciprocal terms in the cyclotomic polynomial, using z + 1/z = 2x.
realCyclotomic :: Integer -> [Integer]
realCyclotomic 1 = [-1,1]
realCyclotomic 2 = [1,1]
realCyclotomic n = L.foldl' combine [middle] (zip upper chebyshev)
  where
    phi = cyclotomic n
    middle = phi !! (length phi `quot` 2)
    upper = drop (length phi `quot` 2 + 1) phi
    chebyshev = [0,2] : zipWith next ([2]:chebyshev) chebyshev
    next a b = zipWith (-) (0 : map (*2) b) (a ++ repeat 0)
    combine zs (a,ys) = zipWith (+) (map (*a) ys) (zs ++ repeat 0)

cyclotomic :: Integer -> [Integer]
cyclotomic 1 = [-1,1]
cyclotomic n
  | m `mod` p == 0 = lifted
  | otherwise = reverse (divide (reverse lifted))
  where
    p = smallest 2
    smallest k | k*k > n = n
               | n `mod` k == 0 = k
               | otherwise = smallest (k+1)
    m = n `quot` p
    phi = cyclotomic m
    lifted = foldr (\a xs -> a : L.genericReplicate (p-1) 0 ++ xs) [1] (init phi)
    divide (a:as)
      | length as >= length phi-1 =
          a : divide (zipWith (-) as (map (*a) (drop 1 (reverse phi)) ++ repeat 0))
    divide _ = []
