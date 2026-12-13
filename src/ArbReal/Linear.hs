module ArbReal.Linear (kernel, integral, mulIndependent) where

import qualified Data.List as L
import Data.Ratio (denominator, numerator)

kernel :: Int -> [[Rational]] -> [[Rational]]
kernel width matrix
  | width < 0 || any ((/= width) . length) matrix = error "kernel: invalid row width"
  | otherwise = go width matrix
  where
    go 0 _ = []
    go n rows = case break ((/= 0) . fst) [(a,bs) | a:bs <- rows] of
      (zeros,[]) ->
        (1 : replicate (n-1) 0) : map (0:) (go (n-1) (map snd zeros))
      (zeros,(a,bs):rest) ->
        let pivot = map (/a) bs
            eliminate (k,xs) = zipWith (\x y -> x - k*y) xs pivot
            reduced = map snd zeros ++ map eliminate rest
        in [negate (sum (zipWith (*) pivot v)) : v | v <- go (n-1) reduced]

integral :: [Rational] -> [Integer]
integral xs = [numerator q * (d `quot` denominator q) | q <- xs]
  where d = L.foldl' lcm 1 (map denominator xs)

mulIndependent :: [Rational] -> Bool
mulIndependent xs = all (/= 0) xs && null (kernel (length xs) rows)
  where
    parts = [(abs (numerator q), denominator q) | q <- xs]
    basis = foldr insert [] [a | (n,d) <- parts, a <- [n,d]]
    rows = [[fromInteger (order p n - order p d) | (n,d) <- parts] | p <- basis]
    order p = fst . strip p

-- Split only shared factors, preserving pairwise coprimality.
insert :: Integer -> [Integer] -> [Integer]
insert 1 ys = ys
insert a [] = [a]
insert a ys@(b:bs)
  | a == b = ys
  | g == 1 = b : insert a bs
  | otherwise = insert (rest a) (insert (rest b) (g:bs))
  where
    g = gcd a b
    rest = snd . strip g

-- Divide out a power in logarithmically many steps.
strip :: Integer -> Integer -> (Integer, Integer)
strip p n
  | n `rem` p /= 0 = (0,n)
  | otherwise = case r `quotRem` p of
      (q,0) -> (2*k+1,q)
      _ -> (2*k,r)
  where (k,r) = strip (p*p) n
