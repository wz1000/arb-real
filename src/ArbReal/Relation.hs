module ArbReal.Relation (relation) where

import Control.Monad (guard)
import Data.Complex (Complex((:+)))
import qualified Data.List as L
import Data.Ratio ((%))

import ArbReal.Bounds (bounds, rectangle)
import ArbReal.Interval (Interval(..))
import ArbReal.Polynomial
import ArbReal.Tower (Tower, isZero)

-- The lattice proposes a relation. Only an exact zero test accepts it.
relation :: Tower -> Int -> [Fraction] -> Maybe [Integer]
relation t bits xs = do
  v:_ <- pure (reduce rows)
  let (cs,residuals) = splitAt n (map round v)
      g = L.foldl' gcd 0 cs
      ks = map (`quot` g) cs
  guard (g /= 0 && all ((<= sum (map abs cs)) . abs) residuals)
  guard (isZero t (L.foldl' (.+.) (rational 0)
           [rational (fromInteger k) .*. x | (x,k) <- zip xs ks, k /= 0]))
  pure ks
  where
    n = length xs
    rows = [ [if i == j then 1 else 0 | j <- [1..n]] ++ coords
           | (i,coords) <- zip [1..] (sample (bits+16)) ]
    scale = 2 ^ bits
    sample p =
      let env = bounds p t
          coord (I l h) = do
            guard (h-l <= 1 % scale)
            pure (fromInteger (round ((l+h)*fromInteger scale/2)))
          point x = do
            a :+ b <- rectangle env x
            traverse coord [a,b]
      in case traverse point xs of
        Nothing -> sample (2*p)
        Just ys -> ys

type Vector = [Rational]

dot :: Vector -> Vector -> Rational
dot a b = sum (zipWith (*) a b)

subtractMultiple :: Vector -> Rational -> Vector -> Vector
subtractMultiple x k y = zipWith (\a b -> a - k*b) x y

-- LLL with exact Gram-Schmidt vectors, newest basis vector first.
reduce :: [Vector] -> [Vector]
reduce = go []
  where
    go done [] = reverse [v | (v,_,_) <- done]
    go done (v:vs) =
      let shorten x (b,u,d) = subtractMultiple x (fromInteger (round (dot x u / d))) b
          w = L.foldl' shorten v done
          orthogonal x (_,u,d) = subtractMultiple x (dot x u / d) u
          z = L.foldl' orthogonal w done
          norm = dot z z
      in case done of
        (b,u,d):rest | norm + dot w u * dot w u / d < 3*d/4 -> go rest (w:b:vs)
        _ -> go ((w,z,norm):done) vs
