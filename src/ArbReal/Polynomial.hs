module ArbReal.Polynomial
  ( Poly(..), Fraction, variable, unitI, rational, asRational, ratioOf, linearTerm
  , splitAffine, variables
  , numeratorP, denominatorP, fromPoly, reduceFraction, (.+.), (.-.), (.*.), (./.), power
  , coefficients, polynomial, binomial, pseudoDivide
  ) where

import Data.Complex (Complex((:+)))
import qualified Data.IntSet as IS
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as M

-- Outer variables have larger indices. Constants are Gaussian rationals.
data Poly = C !(Complex Rational) | P !Int !(Map Integer Poly)
  deriving (Eq, Show)

instance Ord Poly where
  compare (C (a :+ b)) (C (c :+ d)) = compare (a,b) (c,d)
  compare C{} P{} = LT
  compare P{} C{} = GT
  compare (P i p) (P j q) = compare (i,p) (j,q)

data Fraction = F !Poly !Poly deriving (Eq, Ord, Show)

zero, one :: Poly
zero = C (0 :+ 0)
one = C (1 :+ 0)

polynomial :: Int -> Map Integer Poly -> Poly
polynomial j m = case M.toList clean of
  [] -> zero
  [(0,c)] -> c
  _ -> P j clean
  where clean = M.filter (/= zero) m

coefficients :: Int -> Poly -> Map Integer Poly
coefficients j (P k m) | j == k = m
coefficients _ c = M.singleton 0 c

index :: Poly -> Int
index C{} = -1
index (P j _) = j

plus :: Poly -> Poly -> Poly
plus (C (a :+ b)) (C (c :+ d)) = C ((a+c) :+ (b+d))
plus x y = polynomial j (M.unionWith plus (coefficients j x) (coefficients j y))
  where j = max (index x) (index y)

times :: Poly -> Poly -> Poly
times (C (a :+ b)) (C (c :+ d)) = C ((a*c-b*d) :+ (a*d+b*c))
times x y
  | x == zero || y == zero = zero
  | x == one = y
  | y == one = x
  | otherwise = polynomial j $ M.fromListWith plus
      [ (u+v, times a b)
      | (u,a) <- M.toList (coefficients j x)
      , (v,b) <- M.toList (coefficients j y) ]
  where j = max (index x) (index y)

minus :: Poly -> Poly -> Poly
minus a b = plus a (times (C ((-1) :+ 0)) b)

variable :: Int -> Fraction
variable j = F (P j (M.singleton 1 one)) one

variables :: Fraction -> IS.IntSet
variables (F n d) = go n <> go d
  where
    go C{} = IS.empty
    go (P j cs) = IS.insert j (foldMap go cs)

unitI :: Fraction
unitI = F (C (0 :+ 1)) one

rational :: Rational -> Fraction
rational r = F (C (r :+ 0)) one

asRational :: Fraction -> Maybe Rational
asRational (F (C (a :+ 0)) (C (1 :+ 0))) = Just a
asRational _ = Nothing

ratioOf :: Fraction -> Fraction -> Maybe Rational
ratioOf (F a b) (F c d)
  | y == zero = Nothing
  | times (C (r :+ 0)) y == x = Just r
  | otherwise = Nothing
  where
    x = times a d
    y = times b c
    r = leading x / leading y

leading :: Poly -> Rational
leading (C (u :+ v)) = if u == 0 then v else u
leading (P _ m) = leading (snd (M.findMax m))

-- Write x = a + b*y with smaller coefficients for relation finding.
splitAffine :: Fraction -> (Rational, Rational, Fraction)
splitAffine x@(F n d) = (a, b, rest ./. rational b)
  where
    constant (C (u :+ _)) = u
    constant (P _ m) = maybe 0 constant (M.lookup 0 m)
    a = if constant d == 0 then 0 else constant n / constant d
    rest = x .-. rational a
    b | rest == rational 0 = 1
      | otherwise = leading (numeratorP rest) / leading (denominatorP rest)

linearTerm :: Int -> Fraction -> Rational
linearTerm j (F a (C (1 :+ 0))) = go a
  where
    go (P k m)
      | k > j = maybe 0 go (M.lookup 0 m)
      | k == j, Just (C (r :+ _)) <- M.lookup 1 m = r
    go _ = 0
linearTerm _ _ = 0

numeratorP, denominatorP :: Fraction -> Poly
numeratorP (F n _) = n
denominatorP (F _ d) = d

fromPoly :: Poly -> Fraction
fromPoly p = F p one

-- Callers establish nonzero denominators before entering the field.
fraction :: Poly -> Poly -> Fraction
fraction n _ | n == zero = rational 0
fraction n d | n == d = rational 1
fraction n (C (a :+ b)) = F (times n (C ((a/s) :+ (-b/s)))) one
  where s = a*a+b*b
fraction n d = F n d

reduceFraction :: Fraction -> Fraction
reduceFraction x@(F _ (C (1 :+ 0))) = x
reduceFraction (F n d)
  | n == zero = rational 0
  | otherwise = F (exact (exact n g) c) (exact reduced c)
  where
    g = polyGcd n d
    reduced = exact d g
    c = leadingScalar reduced

leadingScalar :: Poly -> Poly
leadingScalar c@C{} = c
leadingScalar (P _ m) = leadingScalar (snd (M.findMax m))

-- Exact division in the polynomial ring, including its coefficient rings.
exact :: Poly -> Poly -> Poly
exact n d
  | d == one = n
  | n == d = one
  | C{} <- d = numeratorP (fraction n d)
  | M.size divisor == 1 =
      polynomial j (M.mapKeysMonotonic (subtract k) (M.map (`exact` b) (coefficients j n)))
  | otherwise = go zero n
  where
    j = index n
    divisor = coefficients j d
    (k,b) = M.findMax divisor
    go q r
      | r == zero = q
      | otherwise = go (plus q t) (minus r (times t d))
      where
        (e,a) = M.findMax (coefficients j r)
        t = polynomial j (M.singleton (e-k) (exact a b))

-- Primitive pseudo-remainders compute the gcd up to a Gaussian unit.
polyGcd :: Poly -> Poly -> Poly
polyGcd x@(P j m) y@(P k n)
  | j < k = polyGcd y x
  | j > k = common y (M.elems m)
  | x == y = x
  | M.size n == 1 =
      let (e,c) = M.findMin n
          degree = min e (fst (M.findMin m))
      in polynomial j (M.singleton degree (common c (M.elems m)))
  | M.size m == 1 = polyGcd y x
  | otherwise = times (polyGcd a b) (primitiveGcd u v)
  where
    (a,u) = split x
    (b,v) = split y
    split p = (content, exact q (leadingScalar q))
      where
        ((_,first),rest) = M.deleteFindMin (coefficients j p)
        content = common first (M.elems rest)
        q = exact p content
    primitiveGcd p q
      | r == zero = q
      | index r < j = one
      | otherwise = primitiveGcd q (snd (split r))
      where r = snd (pseudoDivide j p q)
    common C{} _ = one
    common c [] = c
    common c (p:ps) = common (polyGcd c p) ps
polyGcd _ _ = one

infixl 6 .+., .-.
infixl 7 .*., ./.

(.+.), (.-.), (.*.), (./.) :: Fraction -> Fraction -> Fraction
F a b .+. F c d
  | b == d = fraction (plus a c) b
  | otherwise = fraction (plus (times a d) (times b c)) (times b d)
x .-. F c d = x .+. F (minus zero c) d
F a b .*. F c d = fraction (times a c) (times b d)
F a b ./. F c d = fraction (times a d) (times b c)

power :: Fraction -> Integer -> Fraction
power x k
  | k < 0 = power (rational 1 ./. x) (-k)
  | k == 0 = rational 1
  | k == 1 = x
  | even k = power (x .*. x) (k `quot` 2)
  | otherwise = x .*. power x (k-1)

binomial :: Int -> Integer -> Fraction -> Poly
binomial j n (F a b) = P j (M.fromList [(0,minus zero a),(n,b)])

-- Scale both quotient and remainder to stay in the coefficient ring.
pseudoDivide :: Int -> Poly -> Poly -> (Poly, Poly)
pseudoDivide j dividend divisor = go zero dividend
  where
    (d,b) = M.findMax (coefficients j divisor)
    go q r
      | r == zero || e < d = (q,r)
      | otherwise = go (plus (times b q) t) (minus (times b r) (times t divisor))
      where
        (e,a) = M.findMax (coefficients j r)
        t = polynomial j (M.singleton (e-d) a)
