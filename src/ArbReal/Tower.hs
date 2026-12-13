module ArbReal.Tower
  ( Tower, Generator(..), initial, piValue, adjoin
  , signReal, floorReal, floorExact
  , isZero, Axis(..), Pair(..), pair, relations
  , sine, cosine, angleOrder, rationalCosine
  ) where

import Data.Complex (Complex((:+)))
import Control.Applicative ((<|>))
import Data.IntMap.Lazy (IntMap)
import qualified Data.IntMap.Lazy as IM
import qualified Data.IntSet as IS
import Data.List (find)
import qualified Data.List as L
import qualified Data.Map.Strict as M
import Data.Maybe (listToMaybe, mapMaybe)
import Data.Ratio (approxRational, numerator, denominator)

import ArbReal.Bounds
import ArbReal.Interval (Interval(..))
import ArbReal.Polynomial

initial :: Tower
initial = IM.singleton 0 CirclePi

piValue :: Fraction
piValue = variable 0

sine, cosine :: Int -> Fraction
sine j = (z .-. power z (-1)) ./. (rational 2 .*. unitI) where z = variable j
cosine j = (z .+. power z (-1)) ./. rational 2 where z = variable j

-- Recognize s*cos(2*pi*r) and return s and the reduced denominator of r.
angleOrder :: Tower -> Fraction -> Maybe (Rational,Integer)
angleOrder t x = listToMaybe
  [ (s,denominator r)
  | j <- IS.toList (variables x), Cis a <- [t IM.! j], Just q <- [ratioOf a piValue]
  , (v,r) <- [(sine j,1/4-q/2),(cosine j,q/2)], Just s <- [ratioOf x v], s /= 0 ]

rationalCosine :: Integer -> Maybe Rational
rationalCosine n = lookup n [(1,1),(2,-1),(3,-1/2),(4,0),(6,1/2)]

adjoin :: Generator -> Tower -> (Fraction,Tower)
adjoin (Cis x) t
  | k /= 0 =
      let (z,t') = adjoin (Cis (x .-. rational (fromInteger k/2) .*. piValue)) t
      in (power unitI (k `mod` 4) .*. z,t')
  where k = truncate (2 * linearTerm 0 x)
adjoin g t = case simplify g <|> reuse of
  Just v -> (v,t)
  Nothing -> (variable j,IM.insert j g t)
  where
    j = IM.size t
    reuse = variable . fst <$> find ((== g) . snd) (IM.toList t)
    simplify (Cis x) | x == rational 0 = Just (rational 1)
    simplify (Exponential x) | x == rational 0 = Just (rational 1)
    simplify (Logarithm x) | x == rational 1 = Just (rational 0)
    simplify (Exponential x) = listToMaybe [a | (k,Logarithm a) <- IM.toList t, variable k == x]
    simplify (Logarithm x) = listToMaybe [a | (k,Exponential a) <- IM.toList t, variable k == x]
    simplify (TwiceAtan x) | x == rational 0 = Just (rational 0)
    simplify _ = Nothing

signReal :: Tower -> Fraction -> Ordering
signReal t x
  | Just q <- asRational x = compare q 0
  | otherwise = go 3 64
  where
    go limit bits = case enclose env x of
      Just (I lo hi)
        | lo > 0 -> GT
        | hi < 0 -> LT
        | lo == hi -> EQ
      _ | provesZero (stage limit env t) (numeratorP x) -> EQ
        | otherwise -> go (limit+1) (bits + min bits 512)
      where env = bounds bits t

-- Unlike signReal the input may be complex.
isZero :: Tower -> Fraction -> Bool
isZero t x = case numeratorP x of
  C (a :+ b) -> a == 0 && b == 0
  p -> go p 3 64
  where
    go p limit bits
      | excludesZero env p = False
      | provesZero (stage limit env t) p = True
      | otherwise = go p (limit+1) (bits + min bits 512)
      where env = bounds bits t

floorReal :: Tower -> Fraction -> Integer
floorReal t = fst . floorExact t

-- The flag records whether the floor equals the input.
floorExact :: Tower -> Fraction -> (Integer, Bool)
floorExact t x
  | Just q <- asRational x = (floor q, denominator q == 1)
  | otherwise = go 64
  where
    go p = case enclose (bounds p t) x of
      Just (I lo hi)
        | hi-lo < 1 ->
            let k = floor hi
            in if lo > fromInteger k then (k,False)
               else case signReal t (x .-. rational (fromInteger k)) of
                 LT -> (k-1,False)
                 s -> (k,s == EQ)
      _ -> go (2*p)

-- Real and imaginary exponential arguments span separate rational spaces.
data Axis = RealAxis | Angle deriving Eq
data Pair = Pair Axis Fraction Fraction

pair :: Int -> Generator -> Maybe Pair
pair j g = case g of
  CirclePi -> Just (Pair Angle piValue (rational (-1)))
  Cis a -> Just (Pair Angle a x)
  Exponential a -> Just (Pair RealAxis a x)
  Logarithm a -> Just (Pair RealAxis x a)
  TwiceAtan a -> Just (Pair Angle x ((one .+. u) ./. (one .-. u)))
    where u = unitI .*. a
  Root _ -> Nothing
  where
    x = variable j
    one = rational 1

data Stage = Stage Bounds (IntMap (Maybe Poly))

relations :: Integer -> Tower -> IntMap (Maybe Poly)
relations limit t = table
  where Stage _ table = stage limit (bounds (64 * fromInteger limit) t) t

-- Each definition depends only on the earlier part of this lazy table.
stage :: Integer -> Bounds -> Tower -> Stage
stage limit env t = s
  where
    s = Stage env (IM.mapWithKey relation t)
    relation _ CirclePi = Nothing
    relation j (Root x) = Just (binomial j 2 x)
    relation j g = do
      Pair axis arg value <- pair j g
      let prior = [ (a,v) | (k,h) <- IM.toList (fst (IM.split j t))
                          , Just (Pair axis' a v) <- [pair k h], axis == axis' ]
          isLog = case g of
            Logarithm _ -> True
            TwiceAtan _ -> True
            _ -> False
          guess a = do
            I l h <- enclose env a
            if l <= 0 && h >= 0 then Nothing else do
              I lo hi <- enclose env (arg ./. a)
              pure (approxRational ((lo+hi)/2) ((hi-lo)/2))
          direct = [ (denominator r, [(numerator r,(a,v))])
                   | (a,v) <- prior
                   , Just r <- [ratioOf arg a <|> guess a]
                   , denominator r <= (if isLog then 65536 else 256) + limit
                   , abs (numerator r) <= 65536 + limit ]
          simple = [ (1,terms) | cost <- [0..2], terms <- combinations cost prior ]
          candidates = [ (n,terms) | cost <- [2..limit], n <- [1..cost]
                                   , n > 1 || cost > 3, terms <- combinations (cost-n) prior ]
          check (n,terms) = do
            let rhs = L.foldl' (.+.) (rational 0)
                        [ rational (fromInteger k) .*. a | (k,(a,_)) <- terms ]
                delta = rational (fromInteger n) .*. arg .-. rhs
                productR = L.foldl' (.*.) (rational 1)
                        [ power v k | (k,(_,v)) <- terms ]
                equation = power value n .-. productR
            I lo hi <- enclose env delta
            if lo > 0 || hi < 0 then Nothing
            else if isLog
              then if (axis == RealAxis || (lo > -6 && hi < 6))
                      && provesZero s (numeratorP equation)
                   then Just (numeratorP delta) else Nothing
              else if provesZero s (numeratorP delta)
                   then Just (binomial j n productR) else Nothing
      listToMaybe (mapMaybe check (simple ++ direct ++ candidates))

combinations :: Integer -> [a] -> [[(Integer,a)]]
combinations 0 _ = [[]]
combinations _ [] = []
combinations n (x:xs) = combinations n xs ++
  [ (k,x):rest | m <- [1..n], k <- [m,-m], rest <- combinations (n-m) xs ]

-- A failed proof is inconclusive. Only an enclosure establishes separation.
provesZero :: Stage -> Poly -> Bool
provesZero _ (C (a :+ b)) = a == 0 && b == 0
provesZero s@(Stage env table) p@(P j m)
  | excludesZero env p = False
  | all (provesZero s) m = True
  | Just f <- table IM.! j = commonRoot f p
  | otherwise = False
  where
    -- At each division certify the actual leading coefficient. Earlier
    -- generators can satisfy relations invisible in the formal polynomial.
    trim r = case M.maxViewWithKey (coefficients j r) of
      Nothing -> Just (C (0 :+ 0))
      Just ((_,a),rest)
        | excludesZero env a -> Just r
        | provesZero s a ->
            if M.null rest then Just (C (0 :+ 0)) else trim (polynomial j rest)
        | otherwise -> Nothing

    commonRoot f = loop f
      where
        loop a b = case trim b of
          Nothing -> False
          Just (C (0 :+ 0)) -> excludesZero env (fst (pseudoDivide j f a))
          Just r | P k _ <- r, k == j -> loop r (snd (pseudoDivide j a r))
          _ -> False
