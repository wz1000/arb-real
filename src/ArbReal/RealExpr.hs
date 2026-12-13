module ArbReal.RealExpr
  ( RealExpr, e, toRealExpr, fromRealExpr, toCReal, termToCReal
  , isFiniteDecimal, terminatesWithin, asRational, finiteDecimalPlaces
  , isAlgebraic, isTranscendental
  ) where

import Data.Maybe (isJust)

import ArbReal.CReal (CReal)
import ArbReal.Exact (Exact)
import qualified ArbReal.Exact as R
import ArbReal.Expr (Expr(..), Term(..), Unary(..), Binary(..))
import ArbReal.Oracle (algebraic, toExact, compareReal)

data RealExpr = RealExpr !Expr CReal Exact

e :: RealExpr
e = exp 1

toRealExpr :: Expr -> Either String RealExpr
toRealExpr x = do
  a <- toExact x
  pure (RealExpr x (R.computable a) a)

fromRealExpr :: RealExpr -> Expr
fromRealExpr (RealExpr x _ _) = x

toCReal :: RealExpr -> CReal
toCReal (RealExpr _ x a) = R.certify a x

exact :: RealExpr -> Exact
exact (RealExpr _ _ x) = x

build :: Term RealExpr -> RealExpr
build t = foldr seq (RealExpr x (termToCReal t) (either error id (toExact x))) t
  where x = Expr (fmap fromRealExpr t)

checked :: Term RealExpr -> RealExpr
checked t = seq (exact x) x where x = build t

termToCReal :: Term RealExpr -> CReal
termToCReal t = case t of
  Lit q -> fromRational q
  Pi -> pi
  Imag -> error "expected a real number"
  Unary op a -> let x = toCReal a in case op of
    Neg -> negate x
    Abs -> abs x
    Sign -> case compare a 0 of
      LT -> -1
      EQ -> 0
      GT -> 1
    Floor -> viaOracle
    Ceiling -> viaOracle
    Conj -> x
    Re -> x
    Im -> 0
    Sqrt -> sqrt x
    Exp -> exp x
    Log -> log x
    Sin -> sin x
    Cos -> cos x
    Tan -> tan x
    Asin -> asin x
    Acos -> acos x
    Atan -> atan x
    Sinh -> sinh x
    Cosh -> cosh x
    Tanh -> tanh x
    Asinh -> asinh x
    Acosh -> acosh x
    Atanh -> atanh x
  Binary op a b -> let x = toCReal a; y = toCReal b in case op of
    Add -> x+y
    Sub -> x-y
    Mul -> x*y
    Div -> x/y
    Pow | a < 0 -> viaOracle
        | otherwise -> x ** y
  where
    viaOracle = R.computable (either error id (toExact (Expr (fmap fromRealExpr t))))

isAlgebraic, isTranscendental :: RealExpr -> Bool
isAlgebraic = either error id . algebraic . fromRealExpr
isTranscendental = not . isAlgebraic

-- | Exact rational value, or Nothing for an irrational. Assumes Schanuel.
asRational :: RealExpr -> Maybe Rational
asRational = R.exactRational . exact

finiteDecimalPlaces :: RealExpr -> Maybe Int
finiteDecimalPlaces x = asRational x >>= R.decimalPlaces

isFiniteDecimal :: RealExpr -> Bool
isFiniteDecimal = isJust . finiteDecimalPlaces

terminatesWithin :: Int -> RealExpr -> Bool
terminatesWithin n = R.terminatesWithin n . exact

instance Show RealExpr where
  show x = R.decimal (toCReal x) (exact x)

instance Eq RealExpr where
  x == y = compare x y == EQ

instance Ord RealExpr where
  compare x y = either error id (compareReal (fromRealExpr x) (fromRealExpr y))

instance Num RealExpr where
  fromInteger = fromRational . fromInteger
  x + y = build (Binary Add x y)
  x - y = build (Binary Sub x y)
  x * y = build (Binary Mul x y)
  negate = build . Unary Neg
  abs = build . Unary Abs
  signum = build . Unary Sign

instance Fractional RealExpr where
  fromRational = build . Lit
  x / y = checked (Binary Div x y)

instance Floating RealExpr where
  pi = build Pi
  x ** y = checked (Binary Pow x y)
  sqrt = checked . Unary Sqrt
  exp = build . Unary Exp
  log = checked . Unary Log
  sin = build . Unary Sin
  cos = build . Unary Cos
  tan = checked . Unary Tan
  asin = checked . Unary Asin
  acos = checked . Unary Acos
  atan = build . Unary Atan
  sinh = build . Unary Sinh
  cosh = build . Unary Cosh
  tanh = build . Unary Tanh
  asinh = build . Unary Asinh
  acosh = checked . Unary Acosh
  atanh = checked . Unary Atanh
