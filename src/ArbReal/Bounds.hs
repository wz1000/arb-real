module ArbReal.Bounds
  ( Generator(..), Tower, Bounds, bounds, enclose, excludesZero, rectangle
  ) where

import Control.Applicative ((<|>))
import Control.Monad (foldM)
import Data.Complex (Complex((:+)))
import Data.IntMap.Lazy (IntMap)
import qualified Data.IntMap.Lazy as IM
import qualified Data.Map.Strict as M

import ArbReal.Interval (Interval(..))
import qualified ArbReal.Interval as I
import ArbReal.Polynomial

data Generator
  = CirclePi
  | Exponential Fraction
  | Cis Fraction
  | Logarithm Fraction
  | TwiceAtan Fraction
  | Root Fraction
  deriving (Eq, Ord, Show)

type Tower = IntMap Generator
type Box = Complex Interval
data Bounds = Bounds Int (IntMap (Maybe Box))

point :: Rational -> Interval
point x = I x x

bounds :: Int -> Tower -> Bounds
bounds p t = env
  where
    env = Bounds p (IM.map evaluate t)
    real f x = (:+ point 0) <$> (f p =<< enclose env x)
    evaluate (Exponential x) = real I.exponential x
    evaluate (Logarithm x) = real I.logarithm x
    evaluate (Root x) = real I.squareRoot x
    evaluate (TwiceAtan x) = real (\k y -> I.arctan k y >>= I.mul k (point 2)) x
    evaluate CirclePi = Just (I.piBounds p :+ point 0)
    evaluate (Cis x) = do
      a <- enclose env x
      (:+) <$> I.cosine p a <*> I.sine p a

plus, times :: Int -> Box -> Box -> Maybe Box
plus p (a :+ b) (c :+ d) = (:+) <$> I.add p a c <*> I.add p b d
times p (a :+ b) (c :+ d) = do
  ac <- I.mul p a c
  bd <- I.mul p b d
  ad <- I.mul p a d
  bc <- I.mul p b c
  (:+) <$> I.sub p ac bd <*> I.add p ad bc

box :: Bounds -> Poly -> Maybe Box
box _ (C z) = Just (fmap point z)
box env@(Bounds p xs) (P j m) = do
  x <- xs IM.! j
  let term acc (n,c) = do
        y <- box env c
        z <- raise x n
        times p y z >>= plus p acc
  foldM term (point 0 :+ point 0) (M.toList m)
  where
    raise _ 0 = Just (point 1 :+ point 0)
    raise x 1 = Just x
    raise x n
      | even n = times p x x >>= \y -> raise y (n `quot` 2)
      | otherwise = raise x (n-1) >>= times p x

excludesZero :: Bounds -> Poly -> Bool
excludesZero env x = case box env x of
  Just (a :+ b) -> away a || away b
  Nothing -> False
  where away (I lo hi) = lo > 0 || hi < 0

-- The quotient is real, even when its numerator and denominator are complex.
enclose :: Bounds -> Fraction -> Maybe Interval
enclose env@(Bounds p _) x = do
  a :+ b <- box env (numeratorP x)
  c :+ d <- box env (denominatorP x)
  I.divide p a c <|> I.divide p b d

rectangle :: Bounds -> Fraction -> Maybe Box
rectangle env@(Bounds p _) x = do
  z <- box env (numeratorP x)
  d@(a :+ b) <- box env (denominatorP x)
  conjugate <- (a :+) <$> I.neg p b
  norm :+ _ <- times p d conjugate
  r :+ s <- times p z conjugate
  (:+) <$> I.divide p r norm <*> I.divide p s norm
