module ArbReal.Eval (Value, Eval, apply, checkReal, compareF) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, gets, state)
import Data.Complex (Complex((:+)))
import Data.Ratio (numerator, denominator)

import ArbReal.Expr
import ArbReal.Field
import ArbReal.Polynomial
import ArbReal.Tower

type Value = Complex Fraction
type Eval = StateT Field (Either String)

zero, one, two :: Fraction
zero = rational 0
one = rational 1
two = rational 2

real :: Fraction -> Value
real x = x :+ zero

compareF :: Fraction -> Eval Ordering
compareF x = gets ((`signReal` x) . tower)

checkReal :: Value -> Eval Fraction
checkReal (x :+ y) = do
  s <- compareF y
  if s == EQ then pure x else lift (Left "expected a real number")

gen :: Generator -> Eval Fraction
gen = state . insertGenerator

plus, minus, times :: Value -> Value -> Value
plus (a :+ b) (c :+ d) = (a .+. c) :+ (b .+. d)
minus (a :+ b) (c :+ d) = (a .-. c) :+ (b .-. d)
times (a :+ b) (c :+ d) = (a .*. c .-. b .*. d) :+ (a .*. d .+. b .*. c)

scale :: Fraction -> Value -> Value
scale a = fmap (a .*.)

rotate :: Value -> Value
rotate (x :+ y) = (zero .-. y) :+ x

norm2 :: Value -> Fraction
norm2 (x :+ y) = x .*. x .+. y .*. y

conjugate :: Value -> Value
conjugate (x :+ y) = x :+ (zero .-. y)

divide :: Value -> Value -> Eval Value
divide x y@(a :+ b) = do
  let d = if b == zero then a else norm2 y
  s <- compareF d
  if s == EQ then lift (Left "division by zero")
    else pure (scale (one ./. d) (if b == zero then x else times x (conjugate y)))

sqrtPositive :: Fraction -> Eval Fraction
sqrtPositive x
  | x == one || x == zero = pure x
  | otherwise = gen (Root x)

squareRoot :: Value -> Eval Value
squareRoot z@(a :+ b) = do
  sb <- compareF b
  if sb == EQ then do
    sa <- compareF a
    case sa of
      EQ -> pure (real zero)
      GT -> real <$> sqrtPositive a
      LT -> rotate . real <$> sqrtPositive (zero .-. a)
  else do
    r <- sqrtPositive (norm2 z)
    x <- sqrtPositive ((r .+. a) ./. two)
    pure (x :+ (b ./. (two .*. x)))

logarithm :: Value -> Eval Value
logarithm z@(a :+ b) = do
  sa <- compareF a
  sb <- compareF b
  let halfPi = piValue ./. two
  case (sa,sb) of
    (EQ,EQ) -> lift (Left "logarithm of zero")
    (GT,EQ) -> real <$> gen (Logarithm a)
    (LT,EQ) -> (:+ piValue) <$> gen (Logarithm (zero .-. a))
    _ -> do
      r <- gen (Logarithm (norm2 z))
      theta <- case sa of
        EQ -> pure (if sb == GT then halfPi else zero .-. halfPi)
        _ -> do
          u <- gen (TwiceAtan (b ./. a))
          let offset | sa == GT = zero
                     | sb == GT = piValue
                     | otherwise = zero .-. piValue
          pure (offset .+. u ./. two)
      pure ((r ./. two) :+ theta)

circle :: Fraction -> Eval Value
circle a = do
  z <- gen (Cis a)
  let w = one ./. z
  pure (((z .+. w) ./. two) :+ ((z .-. w) ./. (two .*. unitI)))

exponential :: Value -> Eval Value
exponential (a :+ b) = scale <$> gen (Exponential a) <*> circle b

sinCos :: Value -> Eval (Value,Value)
sinCos (a :+ b) = do
  c :+ s <- circle a
  t <- gen (Exponential b)
  let ch = (t .+. one ./. t) ./. two
      sh = (t .-. one ./. t) ./. two
  pure (s .*. ch :+ c .*. sh, c .*. ch :+ (zero .-. s .*. sh))

intPower :: Value -> Integer -> Value
intPower (a :+ b) n | b == zero = real (power a n)
intPower _ 0 = real one
intPower z 1 = z
intPower z n
  | even n = intPower (times z z) (n `quot` 2)
  | otherwise = times z (intPower z (n-1))

raise :: Value -> Value -> Eval Value
raise x (a :+ b)
  | b == zero, Just r <- asRational a, denominator r == 1, r /= 0 =
      let n = numerator r in
      if n < 0 then intPower <$> divide (real one) x <*> pure (-n)
               else pure (intPower x n)
  | b == zero, a == rational (1/2) = squareRoot x
raise x y@(a :+ b) = do
  s <- compareF (norm2 x)
  if s /= EQ then logarithm x >>= exponential . times y
  else do
    positive <- (== GT) <$> compareF a
    isReal <- (== EQ) <$> compareF b
    if positive && isReal then pure (real zero)
      else lift (Left "zero base requires a positive real exponent")

apply :: Term Value -> Eval Value
apply (Lit r) = pure (real (rational r))
apply Pi = pure (real piValue)
apply Imag = pure (zero :+ one)
apply (Binary op x y) = case op of
  Add -> pure (plus x y)
  Sub -> pure (minus x y)
  Mul -> pure (times x y)
  Div -> divide x y
  Pow -> raise x y
apply (Unary op z@(a :+ b)) = case op of
  Neg -> pure (neg z)
  Conj -> pure (conjugate z)
  Re -> pure (real a)
  Im -> pure (real b)
  Abs -> real <$> magnitude
  Sign -> do
    r <- magnitude
    s <- compareF r
    pure (if s == EQ then real zero else scale (one ./. r) z)
  Floor -> integral id
  Ceiling -> integral (zero .-.)
  Sqrt -> squareRoot z
  Exp -> exponential z
  Log -> logarithm z
  Sin -> fst <$> sinCos z
  Cos -> snd <$> sinCos z
  Tan -> sinCos z >>= uncurry divide
  Sinh -> minusI . fst <$> sinCos (rotate z)
  Cosh -> snd <$> sinCos (rotate z)
  Tanh -> minusI <$> apply (Unary Tan (rotate z))
  Asin -> do
    w <- squareRoot (minus u (times z z))
    minusI <$> logarithm (plus (rotate z) w)
  Acos -> minus (real (piValue ./. two)) <$> apply (Unary Asin z)
  Atan | b == zero -> real . (./. two) <$> gen (TwiceAtan a)
       | otherwise -> minusI <$> apply (Unary Atanh (rotate z))
  Asinh -> squareRoot (plus (times z z) u) >>= logarithm . plus z
  Acosh -> do
    p <- squareRoot (plus z u)
    q <- squareRoot (minus z u)
    logarithm (plus z (times p q))
  Atanh -> do
    p <- logarithm (plus u z)
    q <- logarithm (minus u z)
    pure (scale (rational (1/2)) (minus p q))
  where
    neg = minus (real zero)
    minusI = neg . rotate
    u = real one
    magnitude
      | b == zero = do
          s <- compareF a
          pure (if s == LT then zero .-. a else a)
      | otherwise = do
          s <- compareF (norm2 z)
          if s == EQ then pure zero else sqrtPositive (norm2 z)
    integral f = do
      x <- checkReal z
      n <- gets ((`floorReal` f x) . tower)
      pure (real (f (rational (fromInteger n))))
