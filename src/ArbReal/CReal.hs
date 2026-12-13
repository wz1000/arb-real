module ArbReal.CReal
  ( CReal, fromApprox, limit, approx, compareAt, render, renderApprox, withFloor
  ) where

import Data.Ratio ((%), denominator, numerator)
import Numeric (showIntAtBase)

import ArbReal.Interval (Interval(..))
import qualified ArbReal.Interval as I

-- Shared precision levels. Nothing asks for refinement of the whole expression.
data CReal = Exact !Rational | Steps [Maybe Interval] | Certified CReal (Integer -> Integer)

-- | The callback must return floor (k*x) for every positive k.
withFloor :: CReal -> (Integer -> Integer) -> CReal
withFloor x@Exact{} _ = x
withFloor x@Certified{} _ = x
withFloor x f = Certified x f

precisions :: [Int]
precisions = iterate twice 16
  where
    twice p | p > maxBound `div` 2 = error "CReal: precision overflow"
            | otherwise = 2*p

radius :: Int -> Rational
radius n = 1 % (2 ^ max 0 n)

-- | Supply a rational within 2^(-n) of the same real for every n >= 0.
fromApprox :: (Int -> Rational) -> CReal
fromApprox f = Steps (map enclose precisions)
  where
    enclose n = let q = f n; r = radius n in Just (I (q-r) (q+r))

-- | The nth term must be within 2^(-n) of the limit.
limit :: (Int -> CReal) -> CReal
limit f = fromApprox (\n -> approx (f (n+1)) (n+1))

-- | Absolute error at most 2^(-n) for n >= 0.
approx :: CReal -> Int -> Rational
approx (Exact q) _ = q
approx (Certified x _) n = approx x n
approx (Steps xs) n = refine (dropWhile ((< n) . fst) (zip precisions xs))
  where
    tol = 2 * radius n
    refine ((_,Just (I l h)):_) | h-l <= tol = (l+h)/2
    refine (_:rest) = refine rest
    refine [] = error "CReal: exhausted precision levels"

-- | A certified strict ordering, or Nothing if the gap is too small.
compareAt :: CReal -> CReal -> Int -> Maybe Ordering
compareAt x y n
  | abs gap >= 4 * radius n = Just (compare gap 0)
  | otherwise = Nothing
  where gap = approx x n - approx y n

-- | Round down for certified values. Otherwise use 'renderApprox'.
render :: CReal -> Int -> Int -> Either String String
render (Exact q) = format (\_ k -> floor (q * fromInteger k))
render (Certified _ f) = format (const f)
render x = renderApprox x

-- | Absolute error less than one unit in the last place.
renderApprox :: CReal -> Int -> Int -> Either String String
renderApprox x = format (\n k -> round (approx x n * fromInteger k))

format :: (Int -> Integer -> Integer) -> Int -> Int -> Either String String
format scaled base places
  | base < 2 || base > 36 = Left "base must be between 2 and 36"
  | places < 0 = Left "places must be nonnegative"
  | places > (maxBound-2) `div` width = Left "precision overflow"
  | otherwise = Right (sign ++ digits whole ++ suffix)
  where
    width = length (takeWhile (< base) (iterate (*2) 1))
    b = toInteger base
    scale = b ^ places
    mantissa = scaled (2 + places*width) scale
    sign = if mantissa < 0 then "-" else ""
    (whole, fraction) = abs mantissa `divMod` scale
    digits k = showIntAtBase b ("0123456789abcdefghijklmnopqrstuvwxyz" !!) k ""
    frac = digits fraction
    suffix
      | places == 0 = ""
      | otherwise = '.' : replicate (places - length frac) '0' ++ frac

levels :: CReal -> [Maybe Interval]
levels (Exact q) = repeat (Just (I q q))
levels (Certified x _) = levels x
levels (Steps xs) = xs

unary :: (Int -> Interval -> Maybe Interval) -> CReal -> CReal
unary op = Steps . zipWith (\p x -> x >>= op p) precisions . levels

binary :: (Int -> Interval -> Interval -> Maybe Interval) -> CReal -> CReal -> CReal
binary op x y = Steps (zipWith3 step precisions (levels x) (levels y))
  where step p a b = do u <- a; v <- b; op p u v

instance Num CReal where
  fromInteger = Exact . fromInteger
  Exact a + Exact b = Exact (a+b)
  x + y = binary I.add x y
  Exact a - Exact b = Exact (a-b)
  x - y = binary I.sub x y
  Exact a * Exact b = Exact (a*b)
  x * y = binary I.mul x y
  negate (Exact a) = Exact (-a)
  negate x = unary I.neg x
  abs (Exact a) = Exact (abs a)
  abs x = unary absolute x
    where
      absolute _ (I l h) = Just (I (max 0 (max l (-h))) (max (-l) h))
  signum (Exact a) = Exact (signum a)
  signum x = unary sign x
    where
      sign _ (I l h) | l > 0 = Just (I 1 1)
                     | h < 0 = Just (I (-1) (-1))
                     | l == h = Just (I 0 0)
                     | otherwise = Nothing

instance Fractional CReal where
  fromRational = Exact
  _ / Exact 0 = error "CReal: division by zero"
  Exact a / Exact b = Exact (a/b)
  x / y = binary divide x y
    where
      divide _ _ (I 0 0) = error "CReal: division by zero"
      divide p a b = I.divide p a b

instance Floating CReal where
  pi = Steps (map (Just . I.piBounds) precisions)
  exp = unary I.exponential
  log = unary logarithm
    where
      logarithm _ (I _ h) | h <= 0 = error "CReal: nonpositive logarithm argument"
      logarithm p x = I.logarithm p x
  sqrt = unary root
    where
      root _ (I _ h) | h < 0 = error "CReal: negative square root argument"
      root p x = I.squareRoot p x
  x ** Exact 0 = x / x
  x ** Exact q | denominator q == 1 = x ^^ numerator q
  x ** y = binary power x y
  sin = unary I.sine
  cos = unary I.cosine
  tan x = sin x / cos x
  atan = unary I.arctan
  asin x = 2 * atan (x / (1 + sqrt (1 - x*x)))
  acos x = pi/2 - asin x
  sinh x = (exp x - exp (-x))/2
  cosh x = (exp x + exp (-x))/2
  tanh = extendOdd (\x -> let a = exp (-2*x) in (1-a)/(1+a))
  asinh = extendOdd (\x -> log (x + sqrt (1 + x*x)))
  acosh x = log (x + sqrt (x-1) * sqrt (x+1))
  atanh x = log ((1+x)/(1-x))/2

-- Reflect a continuous branch through zero without deciding the sign there.
extendOdd :: (CReal -> CReal) -> CReal -> CReal
extendOdd f x = binary reflect x (f (abs x))
  where
    reflect _ (I l h) y@(I a b)
      | l >= 0 = Just y
      | h <= 0 = Just (I (-b) (-a))
      | otherwise = Just (I (-r) r)
      where r = max (abs a) (abs b)

power :: Int -> Interval -> Interval -> Maybe Interval
power p x@(I l h) y@(I a b)
  | l > 0 = positive x
  | h < 0 = error "CReal: negative base requires a known integer exponent"
  | h == 0 && b <= 0 = error "CReal: zero base requires a positive exponent"
  | a <= 0 = Nothing
  | h == 0 = Just (I 0 0)
  | otherwise = do
      I _ hi <- positive (I h h)
      pure (I 0 hi)
  where positive u = I.logarithm p u >>= I.mul p y >>= I.exponential p
