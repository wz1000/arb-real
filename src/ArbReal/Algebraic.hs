module ArbReal.Algebraic
  ( Direction, rationalKernel, differentiate
  , Extension(..), extension, extend
  ) where

import Data.IntMap.Strict (IntMap)
import qualified Data.IntMap.Strict as IM
import qualified Data.List as L
import qualified Data.Map.Strict as M

import ArbReal.Linear (integral, kernel, mulIndependent)
import ArbReal.Modular (modularWitness)
import ArbReal.NumberField (numberField)
import ArbReal.Polynomial
import ArbReal.Tower

type Direction = IntMap Fraction
type Row = [Fraction]

zero, one :: Fraction
zero = rational 0
one = rational 1

-- These are field derivations. Independent exponentials are coordinates.
differentiate :: Direction -> Fraction -> Fraction
differentiate d x = (derive d n .-. x .*. derive d b) ./. fromPoly b
  where
    n = numeratorP x
    b = denominatorP x

derive :: Direction -> Poly -> Fraction
derive _ C{} = zero
derive d (P j m) = M.foldlWithKey' term zero m
  where
    dx = IM.findWithDefault zero j d
    timesPower a k | a == zero = zero
                   | otherwise = a .*. power (variable j) k
    term acc k c =
      acc .+. timesPower (derive d c) k
          .+. timesPower (rational (fromInteger k) .*. dx .*. fromPoly c) (k-1)

-- A rational solution still solves every differentiated row. Eliminate a
-- pivot before differentiating so the recursive problem loses one column.
constantRows :: Tower -> [Direction] -> [Row] -> [Row]
constantRows t ds = go
  where
    go rows = case break (not . isZero t . fst) [(a,bs) | a:bs <- rows] of
      ([],[]) -> []
      (zs,[]) -> map (zero:) (go (map snd zs))
      (zs,(a,bs):rest) ->
        let r = map (./. a) bs
            clear k = zipWith (\x y -> x .-. k .*. y)
            extra = [map (differentiate d) r | d <- ds]
            lower = go (map snd zs ++ [clear k xs r | (k,xs) <- rest] ++ extra)
            back xs row = case dropWhile (isZero t . snd) (zip xs row) of
              (k,_):_ -> clear k xs row
              [] -> xs
        in (one : L.foldl' back r lower) : map (zero:) lower

-- After back substitution every derivative of a row is in the lower
-- row span and vanishes in its pivot columns. Its entries are constants.
rationalKernel :: Tower -> [Direction] -> Int -> [Row] -> [[Rational]]
rationalKernel t ds n rows
  | length reduced == n = []
  | [[u,v]] <- reduced, u == one
  , irrationalTrig v || (not (isZero t v) && irrationalTrig (one ./. v)) = []
  | otherwise = kernel n (concatMap expand reduced)
  where
    irrationalTrig x = case angleOrder t x of
      Just (_,k) -> rationalCosine k == Nothing
      Nothing -> False
    reduced = constantRows t ds rows
    expand r = L.transpose (snd (numberField t (map simplify r)))
    simplify x | isZero t x = zero
               | Just q <- ratioOf x one = rational q
               | otherwise = x

-- Any multiplicative relation must annihilate the logarithmic derivatives.
-- Products from the remaining rational kernel are algebraic numbers.
multiplicative :: Tower -> [Direction] -> Axis -> Row -> Int -> Bool
multiplicative t ds axis xs = case products of
  [a] | axis == RealAxis -> const (not (isZero t (a .-. one)))
  _ | Just qs <- traverse asRational products -> const (mulIndependent qs)
    | otherwise -> let (f,vs) = numberField t products in \bound -> modularWitness bound f vs
  where
    rows = [[differentiate d x ./. x | x <- xs] | d <- ds]
    basis = rationalKernel t ds (length xs) rows
    products = [L.foldl' (.*.) one (zipWith power xs (integral v)) | v <- basis]

data Extension = Free | Radical Integer Fraction | Product [(Rational,Fraction)]

-- A candidate occupies the last slot while its dependency is being tested.
extension :: Tower -> [Direction] -> Int -> Generator -> Extension
extension _ _ _ CirclePi = Free
extension _ _ _ (Root x) = Radical 2 x
extension t ds j g
  | Just p <- relations 3 t IM.! j = defining p
  | otherwise = case pair j g of
      Nothing -> error "missing generator pair"
      Just (Pair axis arg value) ->
        let earlier = [(a,v) | d <- ds, let k = fst (IM.findMin d)
                             , Just (Pair b a v) <- [pair k (t IM.! k)], axis == b]
            args = map fst earlier ++ [arg]
            rows = [map (differentiate d) args | d <- ds] ++ [args]
            images = value : [v | (a,v) <- earlier, axis /= Angle || a /= piValue]
        in case g of
          Logarithm _ -> logarithm axis images
          TwiceAtan _ -> logarithm axis images
          _ -> case rationalKernel t ds (length args) rows of
            cs:_ | last cs /= 0
                 , isZero t (L.foldl' (.+.) zero (zipWith (.*.) (map rational cs) args)) ->
              Product [(-k / last cs,v) | (k,(_,v)) <- zip cs earlier, k /= 0]
            _ -> Free
  where
    defining p =
      let m = coefficients j p
          (n,b) = M.findMax m
          a = maybe zero fromPoly (M.lookup 0 m)
      in Radical n (reduceFraction ((zero .-. a) ./. fromPoly b))
    logarithm axis images = search 3
      where
        independent = multiplicative t ds axis images
        search limit
          | independent (fromInteger limit * 64) = Free
          | Just f <- relations (limit+1) t IM.! j = defining f
          | otherwise = search (limit+1)

extend :: [Direction] -> Int -> Extension -> [Direction]
extend ds j Free = IM.singleton j one : ds
extend ds j ext = [IM.insert j (slope d) d | d <- ds]
  where
    slope d = case ext of
      Radical 1 a -> differentiate d a
      Radical n a -> variable j .*. differentiate d a ./. (rational (fromInteger n) .*. a)
      Product terms -> variable j .*. L.foldl' (.+.) zero
        [rational k .*. (differentiate d v ./. v) | (k,v) <- terms]

