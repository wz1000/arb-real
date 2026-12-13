module ArbReal.NumberField (numberField) where

import Data.Complex (Complex((:+)))
import Control.Monad (guard)
import Data.List (elemIndex, nub)
import Data.Maybe (listToMaybe, mapMaybe)
import Data.Ratio ((%))

import ArbReal.Polynomial
import ArbReal.Relation (relation)
import ArbReal.Tower (Tower)

-- All inputs must be algebraic. Coefficients use ascending powers.
numberField :: Tower -> [Fraction] -> ([Integer], [[Rational]])
numberField t xs
  | Just qs <- traverse asRational xs = ([0,1], map (:[]) qs)
  | Just zs <- traverse gaussian xs = ([1,0,1], zs)
  | otherwise = search 1
  where
    gaussian x = case (numeratorP x, denominatorP x) of
      (C (a :+ b), C (1 :+ 0)) -> Just [a,b]
      _ -> Nothing
    generators = nub [maybe x (const unitI) (gaussian x) | x <- xs, asRational x == Nothing]
    -- Each pair of embeddings coincides on this sum at finitely many k.
    theta k = foldr (\x y -> x .+. rational (fromIntegral k) .*. y) (rational 0) generators
    search s = case mapMaybe (attempt s) (nub (generators ++ map theta [1..s])) of
      result:_ -> result
      [] -> search (s+1)
    attempt s a = do
      let powers = iterate (.*. a) (rational 1)
          rel = relation t (48*s)
      cs <- listToMaybe (mapMaybe (\d -> rel (take (d+1) powers)) [1..2*s])
      let f = reverse (dropWhile (== 0) (reverse cs))
          basis = take (length f - 1) powers
          coords x
            | Just q <- asRational x = Just (q : replicate (length basis - 1) 0)
            | Just j <- elemIndex x basis = Just [if i == j then 1 else 0 | i <- [0..length basis-1]]
            | otherwise = do
                k:vs <- rel (x:basis)
                guard (k /= 0)
                pure [v % (-k) | v <- vs]
      guard (irreducible f)
      values <- traverse coords xs
      pure (if last f < 0 then map negate f else f, values)

irreducible :: [Integer] -> Bool
irreducible [_,_] = True
irreducible [a,b,c] = not (square (b*b-4*a*c))
  where
    square n = n >= 0 && go (max 1 n)
      where
        go x
          | x == 0 || y >= x = x*x == n
          | otherwise = go y
          where y = (x + n `quot` x) `quot` 2
irreducible f = all ((/= 0) . snd) points && not (factor [] [1] choices)
  where
    degree = length f - 1
    at x = foldr (\a y -> a + x*y) 0
    samples = 0 : concat [[i,-i] | i <- [1..]]
    points = [(x,at x f) | x <- take (degree `quot` 2 + 1) samples]
    choices = [(x,divisors (abs y)) | (x,y) <- points]

    -- Kronecker interpolation. Each factor value divides f(x), and
    -- each successive Newton coefficient must be integral.
    factor g _ [] = divides (dropWhile (== 0) (reverse g))
    factor g basis ((x,ds):rest) = or
      [ factor next basis' rest
      | d <- ds, z <- if null g then [d] else [d,-d]
      , let (q,r) = (z - value) `quotRem` step, r == 0
      , let next = zipWith (+) (g ++ [0]) (map (*q) basis) ]
      where
        value = at x g
        step = at x basis
        basis' = zipWith (-) (0:basis) (map (*x) basis ++ [0])

    divides g@(c:_:_) = loop (reverse f)
      where
        loop [] = True
        loop h@(a:_) = length h >= length g && r == 0 && loop rest
          where
            (q,r) = a `quotRem` c
            rest = dropWhile (== 0) (zipWith (-) h (map (*q) g ++ repeat 0))
    divides _ = False

divisors :: Integer -> [Integer]
divisors n =
  [ d | i <- takeWhile (\k -> k*k <= n) [1..]
      , let (q,r) = n `quotRem` i, r == 0, d <- if i == q then [i] else [i,q] ]
