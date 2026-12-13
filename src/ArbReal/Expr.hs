module ArbReal.Expr
  ( Expr(..), Term(..), Unary(..), Binary(..)
  , e, i, parseExpr, parseQuery, arithmeticParser, variableName
  ) where

import Data.Bifunctor (first)
import Text.Parsec
import Text.Parsec.String (Parser)

newtype Expr = Expr (Term Expr)
  deriving (Eq, Ord, Show)

data Term a
  = Lit Rational | Pi | Imag
  | Unary Unary a | Binary Binary a a
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

data Unary
  = Neg | Abs | Sign | Sqrt | Exp | Log
  | Sin | Cos | Tan | Asin | Acos | Atan
  | Sinh | Cosh | Tanh | Asinh | Acosh | Atanh
  | Floor | Ceiling | Conj | Re | Im
  deriving (Eq, Ord, Show)

data Binary = Add | Sub | Mul | Div | Pow
  deriving (Eq, Ord, Show)

e :: Floating a => a
e = exp 1

i :: Expr
i = Expr Imag

unary :: Unary -> Expr -> Expr
unary op = Expr . Unary op

binary :: Binary -> Expr -> Expr -> Expr
binary op x y = Expr (Binary op x y)

instance Num Expr where
  fromInteger = fromRational . fromInteger
  (+) = binary Add
  (-) = binary Sub
  (*) = binary Mul
  negate = unary Neg
  abs = unary Abs
  signum = unary Sign

instance Fractional Expr where
  fromRational = Expr . Lit
  (/) = binary Div

instance Floating Expr where
  pi = Expr Pi
  (**) = binary Pow
  sqrt = unary Sqrt
  exp = unary Exp
  log = unary Log
  sin = unary Sin
  cos = unary Cos
  tan = unary Tan
  asin = unary Asin
  acos = unary Acos
  atan = unary Atan
  sinh = unary Sinh
  cosh = unary Cosh
  tanh = unary Tanh
  asinh = unary Asinh
  acosh = unary Acosh
  atanh = unary Atanh

parseExpr :: String -> Either String Expr
parseExpr = run expression

parseQuery :: String -> Either String (Expr, Maybe Expr)
parseQuery = run ((,) <$> expression <*> optionMaybe (equals *> expression))
  where
    equals = lexeme (char '=' *> optional (char '='))

run :: Parser a -> String -> Either String a
run p = first show . parse (spaces *> p <* eof) "input"

lexeme :: Parser a -> Parser a
lexeme p = p <* spaces

symbol :: Char -> Parser Char
symbol = lexeme . char

expression :: Parser Expr
expression = arithmeticParser Expr (\name -> unexpected ("name " ++ show name))

arithmeticParser :: (Term a -> a) -> (String -> Parser a) -> Parser a
arithmeticParser node variable = expr
  where
    expr = chainl1 term (op Add '+' <|> op Sub '-')
    op f c = (\x y -> node (Binary f x y)) <$ symbol c
    term = chainl1 signed (op Mul '*' <|> op Div '/')
    signed = node . Unary Neg <$> (symbol '-' *> signed) <|> symbol '+' *> signed <|> power
    power = do
      x <- parens <|> (node . Lit <$> lexeme literal) <|> named
      option x (node . Binary Pow x <$> (powerOp *> signed))
    powerOp = symbol '^' <|> lexeme (try (char '*' *> char '*'))
    parens = between (symbol '(') (symbol ')') expr
    named = do
      name <- identifier
      case lookup name (constants node) of
        Just c -> pure c
        Nothing -> case lookup name functions of
          Just f -> node . Unary f <$> parens
          Nothing -> variable name

literal :: Parser Rational
literal = do
  whole <- many digit
  fraction <- if null whole
    then char '.' *> many1 digit
    else option "" (char '.' *> many digit)
  scale <- option 0 $ do
    _ <- oneOf "eE"
    sign <- option id (negate <$ char '-' <|> id <$ char '+')
    sign . read <$> many1 digit
  let coefficient = read (whole ++ fraction) :: Integer
  pure (fromInteger coefficient * 10 ^^ (scale - toInteger (length fraction)))

identifier :: Parser String
identifier = lexeme ((:) <$> letter <*> many (alphaNum <|> char '_'))

variableName :: Parser String
variableName = do
  name <- identifier
  if elem name (map fst (constants Expr)) || elem name (map fst functions)
    then unexpected ("reserved name " ++ show name)
    else pure name

constants :: (Term a -> a) -> [(String,a)]
constants node =
  [("pi",node Pi),("π",node Pi),("e",node (Unary Exp (node (Lit 1)))),("i",node Imag)]

functions :: [(String,Unary)]
functions =
  [ ("abs", Abs), ("sign", Sign), ("signum", Sign), ("sqrt", Sqrt)
  , ("exp", Exp), ("log", Log), ("ln", Log)
  , ("sin", Sin), ("cos", Cos), ("tan", Tan)
  , ("asin", Asin), ("acos", Acos), ("atan", Atan)
  , ("sinh", Sinh), ("cosh", Cosh), ("tanh", Tanh)
  , ("asinh", Asinh), ("acosh", Acosh), ("atanh", Atanh)
  , ("floor", Floor), ("ceiling", Ceiling), ("ceil", Ceiling)
  , ("conj", Conj), ("re", Re), ("im", Im)
  ]
