module ArbReal.Exact
  ( Exact, fromField, computable, certify
  , decimal, exactRational, decimalPlaces, terminatesWithin
  ) where

import Data.Char (intToDigit)
import Data.Ratio ((%), numerator, denominator)

import ArbReal.Bounds (bounds, enclose)
import ArbReal.CReal (CReal, approx, fromApprox, withFloor)
import ArbReal.Field (Field, algebraicOverQ, tower)
import ArbReal.Interval (Interval(..))
import ArbReal.NumberField (numberField)
import ArbReal.Polynomial (Fraction, asRational, rational, ratioOf, splitAffine, (.*.), (.-.))
import ArbReal.Tower (angleOrder, floorExact, floorReal, rationalCosine, signReal)

data Exact = Real Field Fraction

fromField :: Field -> Fraction -> Exact
fromField = Real

modulus :: Int -> Rational
modulus n = 1 % (2 ^ max 0 n)

computable :: Exact -> CReal
computable a@(Real field x)
  | Just q <- asRational x = fromRational q
  | otherwise = certify a (fromApprox (\n -> refine (2 * modulus n) (max 16 (n + 8))))
  where
    refine tolerance p = case enclose (bounds p (tower field)) x of
      Just (I lo hi) | hi-lo <= tolerance -> (lo+hi)/2
      _ -> refine tolerance (2*p)

decimal :: CReal -> Exact -> String
decimal value (Real field x)
  | Just q <- asRational x = rationalDigits q
  | signReal t x == LT = '-' : digits (rational 0 .-. x)
  | otherwise = digits x
  where
    t = tower field
    digits y = show whole ++ if exact then "" else '.' : blocks 0 16
      where
        (whole,exact) = prefix 0
        prefix n
          | lo > fromInteger k && hi < fromInteger (k+1) = (k,False)
          | otherwise = floorExact t (y .*. rational scale)
          where
            bits = 4*n+8
            scale = 10 ^ n
            mid = abs (approx value bits) * scale
            err = modulus bits * scale
            (lo,hi) = (mid-err,mid+err)
            k = floor lo
        blocks start end =
          let (n,done) = prefix end
              width = end - start
              chunk = show (n `mod` (10 ^ width))
              padded = replicate (width - length chunk) '0' ++ chunk
          in if done then reverse (dropWhile (== '0') (reverse padded))
                     else padded ++ blocks end (2*end)

rationalDigits :: Rational -> String
rationalDigits q = sign ++ show whole ++ if rest == 0 then "" else '.' : go rest
  where
    sign = if q < 0 then "-" else ""
    d = denominator q
    (whole,rest) = abs (numerator q) `divMod` d
    go 0 = ""
    go r = let (a,b) = (10*r) `divMod` d in intToDigit (fromInteger a) : go b

terminatesWithin :: Int -> Exact -> Bool
terminatesWithin n (Real field x)
  | n < 0 = error "terminatesWithin: negative number of places"
  | otherwise = snd (floorExact (tower field) y)
  where y = x .*. rational (10 ^ n)

exactRational :: Exact -> Maybe Rational
exactRational (Real field x)
  | Just q <- ratioOf x (rational 1) = Just q
  | Just (s,n) <- angleOrder (tower field) x = (s*) <$> rationalCosine n
  | not (algebraicOverQ field [x]) = Nothing
  | otherwise = case numberField (tower field) [y] of
      (_, [[q]]) -> Just (a + b*q)
      _ -> Nothing
  where (a,b,y) = splitAffine x

decimalPlaces :: Rational -> Maybe Int
decimalPlaces q
  | rest == 1 = Just (max twos fives)
  | otherwise = Nothing
  where
    (twos,oddPart) = strip 2 0 (denominator q)
    (fives,rest) = strip 5 0 oddPart
    strip p k n = case n `quotRem` p of
      (d,0) -> strip p (k+1) d
      _ -> (k,n)

certify :: Exact -> CReal -> CReal
certify a x = withFloor x (scaled a)
  where
    scaled (Real field y) k = floorReal (tower field) (y .*. rational (fromInteger k))
