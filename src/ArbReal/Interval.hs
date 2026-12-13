{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}

module ArbReal.Interval
  ( Interval (..)
  , add, sub, mul, divide, neg
  , exponential, logarithm, sine, cosine, arctan, squareRoot, piBounds
  ) where

import Data.Bits (shiftL)
import Data.Ratio ((%), denominator, numerator)
import GHC.Exts (Int (I#))
import GHC.Integer.Logarithms (integerLog2#)

data Interval = I !Rational !Rational deriving (Eq, Show)

power :: Int -> Integer
power p = 1 `shiftL` max 0 p

bits :: Integer -> Int
bits 0 = 0
bits n = 1 + I# (integerLog2# (abs n))

working :: Int -> Int
working p = max 0 p + bits (toInteger p) + 8

outward :: Int -> Interval -> Interval
outward p (I a b) = I (floor (a * s) % d) (ceiling (b * s) % d)
  where
    d = power p
    s = fromInteger d

plus :: Interval -> Interval -> Interval
plus (I a b) (I c d) = I (a + c) (b + d)

scale :: Rational -> Interval -> Interval
scale k (I a b)
  | k < 0 = I (k * b) (k * a)
  | otherwise = I (k * a) (k * b)

add, sub, mul, divide :: Int -> Interval -> Interval -> Maybe Interval
add p x y = Just (outward p (plus x y))
sub p x y = add p x (scale (-1) y)
mul p (I a b) (I c d) = Just (outward p (I (minimum xs) (maximum xs)))
  where xs = [a*c, a*d, b*c, b*d]
divide p x (I c d)
  | c <= 0 && d >= 0 = Nothing
  | otherwise = mul p x (I (1/d) (1/c))

neg :: Int -> Interval -> Maybe Interval
neg p = Just . outward p . scale (-1)

increasing :: Int -> (Rational -> Interval) -> Interval -> Maybe Interval
increasing p f (I a b) = Just (outward p (I lo hi))
  where
    left@(I lo _) = f a
    I _ hi = if a == b then left else f b

-- Successive terms have ratio q * u/v of absolute value at most 1/2.
-- Accumulate in fixed point, bounding the remaining tail by twice its first term.
series :: Int -> Rational -> Rational -> (Integer -> (Integer, Integer)) -> Interval
series p first q ratio = go 0 0 0 (floor t) (ceiling t)
  where
    d = power p
    t = first * fromInteger d
    go !n !a !b !l !h
      | bound <= 1 = I ((a - 2*bound) % d) ((b + 2*bound) % d)
      | otherwise = go (n+1) (a+l) (b+h) lower upper
      where
        bound = max (abs l) (abs h)
        (u, v) = ratio n
        num = numerator q * u
        den = denominator q * v
        x = l * num
        y = h * num
        lower = min x y `div` den
        upper = negate (negate (max x y) `div` den)

oddRatio :: Integer -> (Integer, Integer)
oddRatio n = (2*n+1, 2*n+3)

smallAtan :: Int -> Rational -> Interval
smallAtan p x = series p x (-x*x) oddRatio

piBounds :: Int -> Interval
piBounds p = outward p (plus (scale 16 (atan' (1/5))) (scale (-4) (atan' (1/239))))
  where atan' = smallAtan (working p)

arctan :: Int -> Interval -> Maybe Interval
arctan p = increasing p angle
  where
    prec = working p
    a = smallAtan prec
    circle = piBounds prec
    angle x
      | x < 0 = scale (-1) (angle (-x))
      | x <= 1/2 = a x
      | x <= 2 = plus (scale (1/4) circle) (a ((x-1)/(x+1)))
      | otherwise = plus (scale (1/2) circle) (a (-1/x))

logarithm :: Int -> Interval -> Maybe Interval
logarithm p x@(I lo _)
  | lo <= 0 = Nothing
  | otherwise = increasing p logAt x
  where
    logAt a = plus (scale (fromIntegral k) (smallLog 2)) (smallLog reduced)
      where
        k = bits (numerator a) - bits (denominator a)
        reduced = a * (power (-k) % power k)
        prec = working p + bits (toInteger k)
        smallLog y = scale 2 (series prec z (z*z) oddRatio)
          where z = (y-1)/(y+1)

exponential :: Int -> Interval -> Maybe Interval
exponential p = increasing p expAt
  where
    expAt x
      | x <= -fromIntegral (max 0 p) = I 0 (1 % power p)
      | otherwise = square k (series prec 1 y (\n -> (1, n+1)))
      where
        k = bits (floor (2 * abs x))
        prec = working p + k
        y = x / fromInteger (power k)
        square 0 z = z
        square n (I l h) = square (n-1) (outward prec (I (max 0 l * l) (h*h)))

sine, cosine :: Int -> Interval -> Maybe Interval
sine = trig 0
cosine = trig 1

trig :: Integer -> Int -> Interval -> Maybe Interval
trig offset p (I lo hi)
  | hi-lo >= 2 = Just (I (-1) 1)
  | otherwise = Just (outward p (I (max (-1) (l-err)) (min 1 (h+err))))
  where
    mid = (lo+hi)/2
    prec = working p
    I a b = piBounds (prec + bits (floor (abs mid)))
    halfPi = (a+b)/4
    k = round (mid / halfPi)
    r = mid - fromInteger k * halfPi
    -- Both functions are 1-Lipschitz, including across quadrant boundaries.
    err = (hi-lo)/2 + fromInteger (abs k) * (b-a)/4
    quadrant = (k+offset) `mod` 4
    start = if even quadrant then 1 else 0
    factor n = (1, (2*n+start+1)*(2*n+start+2))
    value = series prec (if even quadrant then r else 1) (-r*r) factor
    I l h = if quadrant < 2 then value else scale (-1) value

squareRoot :: Int -> Interval -> Maybe Interval
squareRoot p (I lo hi)
  | hi < 0 = Nothing
  | otherwise = Just (I (floorRoot (max 0 lo) % d) (upper % d))
  where
    d = power p
    floorRoot x = integerRoot ((numerator x * d * d) `div` denominator x)
    r = floorRoot hi
    upper = if r*r * denominator hi == numerator hi * d * d then r else r+1

integerRoot :: Integer -> Integer
integerRoot 0 = 0
integerRoot n = go (power ((bits n + 1) `div` 2))
  where
    go x
      | y >= x = x
      | otherwise = go y
      where y = (x + n `div` x) `div` 2
