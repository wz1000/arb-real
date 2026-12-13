module ArbReal.Modular (modularWitness) where

import Data.List (find)
import Data.Maybe (mapMaybe)
import Data.Ratio (denominator, numerator)

-- The irreducible polynomial and field elements use ascending powers.
modularWitness :: Int -> [Integer] -> [[Rational]] -> Bool
modularWitness _ _ [] = True
modularWitness bound f xs
  | length f < 2 = False
  | otherwise = any witness (dropWhile (<= toInteger (length f)) primes)
  where
    primes = takeWhile (<= toInteger bound) allPrimes
    reductions =
      [ (p, specialize p f cs)
      | p <- primes, last f `mod` p /= 0
      , Just cs <- [traverse (traverse (reduce p)) xs] ]

    -- Away from the field's torsion, full rank forces indefinite
    -- divisibility of every relation by ell.
    witness ell = fullRank ell (length xs)
      [ row | (p,values) <- reductions, (p-1) `mod` ell == 0
            , row <- mapMaybe (logRow ell p) values ]

allPrimes :: [Integer]
allPrimes = 2 : filter prime [3,5..]
  where
    prime n = all (\p -> n `mod` p /= 0) (takeWhile (\p -> p*p <= n) allPrimes)

powMod :: Integer -> Integer -> Integer -> Integer
powMod _ _ 0 = 1
powMod p x n = (if odd n then x*y else y) `mod` p
  where y = powMod p (x*x `mod` p) (n `quot` 2)

reduce :: Integer -> Rational -> Maybe Integer
reduce p x
  | d == 0 = Nothing
  | otherwise = Just (numerator x * powMod p d (p-2) `mod` p)
  where d = denominator x `mod` p

specialize :: Integer -> [Integer] -> [[Integer]] -> [[Integer]]
specialize p f xs =
  [ vs | x <- roots, let vs = map (at x) xs, all (/= 0) vs ]
  where
    at x = foldr (\c y -> (c+x*y) `mod` p) 0
    roots = case f of
      [a,b] -> [(-a * powMod p b (p-2)) `mod` p]
      _ -> [x | x <- [0..p-1], at x f == 0]

-- Any nonidentity image generates the subgroup of order ell.
logRow :: Integer -> Integer -> [Integer] -> Maybe [Integer]
logRow ell p vs = do
  let images = map (\x -> powMod p x ((p-1) `quot` ell)) vs
  g <- find (/= 1) images
  let table = zip (iterate (\x -> x*g `mod` p) 1) [0..ell-1]
  traverse (`lookup` table) images

fullRank :: Integer -> Int -> [[Integer]] -> Bool
fullRank _ 0 _ = True
fullRank ell n rows = case break ((/= 0) . fst) [(a,as) | a:as <- rows] of
  (before,(a,as):after) ->
    let eliminate (b,bs) = zipWith (\x y -> (a*x-b*y) `mod` ell) bs as
    in fullRank ell (n-1) (map snd before ++ map eliminate after)
  _ -> False
