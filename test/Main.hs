module Main where

import Control.Exception (ErrorCall, evaluate, try)
import Control.Monad (forM_, unless)
import Data.Complex (Complex((:+)))
import Data.Either (isLeft)
import Data.List (sort)
import System.Exit (die)
import System.Timeout (timeout)

import ArbReal
import qualified ArbReal.RealExpr as R
import CRealTests (checkCReals)
import LeanExamples (examples)

check :: String -> Bool -> IO ()
check label ok = do
  result <- timeout 5000000 (evaluate ok)
  unless (result == Just True) (die (label ++ if result == Nothing then " timed out" else " failed"))

equalities, inequalities, undefinedInputs :: [String]
equalities =
  [ "sin(pi + 2*sin(e)) = -sin(2*sin(e))"
  , "sin(e+e) == sin(2*e)"
  , "sin(e)^2 + cos(e)^2 = 1"
  , "sin(pi*2*10^20) = 0"
  , "sin(e + 100000000*pi) = sin(e)"
  , "sin(e+pi/2) = cos(e)"
  , "sin(e + pi*e) = sin(e)*cos(pi*e) + cos(e)*sin(pi*e)"
  , "sin((e+pi)/10) = sin(e/10)*cos(pi/10)+cos(e/10)*sin(pi/10)"
  , "sin(pi/6) = 1/2"
  , "sin(pi/7)^2 + sin(2*pi/7)^2 + sin(3*pi/7)^2 = 7/4"
  , "cos(pi/5) = (sqrt(5)+1)/4"
  , "tan(pi/4) = 1"
  , "sqrt(3+2*sqrt(2)) = 1+sqrt(2)"
  , "sqrt(2)*sqrt(3) = sqrt(6)"
  , "log(12) = 2*log(2)+log(3)"
  , "log(2^100) = 100*log(2)"
  , "log(e^pi) = pi"
  , "exp(log(pi)) = pi"
  , "pi^e = exp(e*log(pi))"
  , "exp(1+pi) = e*exp(pi)"
  , "exp(1000*log(2)) = 2^1000"
  , "exp(1/3)^3 = e"
  , "(2^(1/3))^3 = 2"
  , "4*atan(1/5)-atan(1/239) = pi/4"
  , "asin(1/2) = pi/6"
  , "acos(0) = pi/2"
  , "atan(tan(1)) = 1"
  , "cosh(pi)^2-sinh(pi)^2 = 1"
  , "atanh(tanh(1)) = 1"
  , "exp(i*pi) = -1"
  , "log(exp(3*pi*i)) = pi*i"
  , "exp(i*pi/3)^2 - exp(i*pi/3) + 1 = 0"
  , "log(-1) = pi*i"
  , "sqrt(-1) = i"
  , "sqrt(3+4*i) = 2+i"
  , "sqrt(-3-4*i) = 1-2*i"
  , "abs(3+4*i) = 5"
  , "conj(1+i) = 1-i"
  , "floor(log(1000)/log(10)) = 3"
  , "ceil(-pi) = -3"
  , "1/(2+pi) + pi/(2*(2+pi)) = .5"
  , "0.1 + 0.2 = 3e-1"
  , "-2^2 = -4"
  , "2^3^2 = 512"
  ]

inequalities =
  [ "sin(2*e) = 2*sin(e)"
  , "pi*e = pi^e"
  , "log(exp(3*pi*i)) = 3*pi*i"
  , "sqrt(2) = -sqrt(2)"
  , "exp(1e-60) = 1"
  , "exp(1e-100) + e = 1 + 2.71828182845904523536"
  , "1 = 1+i"
  , "sin(pi+1e-100) = 0"
  ]

undefinedInputs =
  [ "0/0", "1/sin(pi)", "0*log(0)", "0^0", "0^(-2)"
  , "tan(pi/2)", "floor(i)", "atanh(1)", "1/(2*sin(pi/6)-1)"
  ]

checkRealExpr :: IO ()
checkRealExpr = do
  let x = sin (pi + e) :: RealExpr
  check "Euler constant in Expr" (parseExpr "sin(pi + e)" == Right (sin (pi + e)))
  check "Euler constant in RealExpr" (fromRealExpr x == sin (pi + e))
  check "parsed exponential" (parseExpr "e" == Right (exp 1))
  check "term power" (renderApprox (termToCReal (Binary Pow pi (sqrt 2))) 10 12 ==
    Right "5.047497267371")
  check "exact sign at zero" (approx (toCReal (signum (sin pi))) 100 == 0)
  check "exact exponent" (approx (toCReal ((-2) ** (2*sin (pi/6)))) 80 == -2)
  check "real projection" (renderApprox (toCReal x) 10 16 == Right "-0.4107812905029087")
  check "certified floor" (render (toCReal (-1/3)) 10 5 == Right "-0.33334")
  check "projected cancellation" (render (toCReal (sin pi - 1e-100)) 10 3 == Right "-0.001")
  check "sine at pi" ((sin pi :: RealExpr) == 0)
  check "real powers" (pi ** realE < realE ** pi)
  check "real e" (R.e == exp 1)
  check "squared root" (sqrt 2 * sqrt 2 == (2 :: RealExpr))
  check "sine shift" (x == negate (sin realE))
  check "exact comparison" (compare (sin (pi/6) :: RealExpr) (1/2) == EQ)
  check "tiny gap" (exp 1e-100 > (1 :: RealExpr))
  check "sorting" (sort [pi, realE, 3, sin pi] == [0, realE, 3, pi])
  check "real round trip" (toRealExpr (fromRealExpr x) == Right x)
  check "real complex result" (toRealExpr (exp (i*pi)) == Right (-1))
  check "non-real input" (isLeft (toRealExpr i))
  check "undefined input" (isLeft (toRealExpr (1/0)))
  forM_ [ ("negative root", sqrt (-1)), ("zero divisor", 1/0)
        , ("negative log", log (-1)), ("nested non-real", abs (sqrt (-1)))
        , ("nested undefined", 0 * (1/0)) ] $ \(label, y) -> do
    result <- timeout 5000000 (try @ErrorCall (evaluate (y :: RealExpr)))
    unless (maybe False isLeft result) (die (label ++ " expected ErrorCall"))

checkAlgebraicity :: IO ()
checkAlgebraicity = do
  let alg =
        [ ("rational", 1/3)
        , ("nested radical", sqrt (2 + sqrt 3))
        , ("cube root", 2 ** (1/3))
        , ("sine at rational angle", sin (pi/7))
        , ("large angle denominator", sin (pi/1000))
        , ("dependent radical", sqrt (pi*pi) - pi + sqrt 2)
        , ("log of a power", log (pi*pi) / log pi)
        , ("quadratic units", log (1+sqrt 2) + log (sqrt 2-1))
        , ("rational angle from atan", atan 1 / pi)
        , ("log combination", exp (log 3 + log 5 + log 7 + log 11))
        , ("log cancellation", (log (pi ** realE) - log (realE ** pi) + pi) / (8*realE*log pi))
        , ("cancel pi", pi ** 2 / pi ** 2)
        , ("dependent logs", log 8 / log 4)
        , ("product in log", log 12 - log 3 - 2*log 2)
        , ("sum in exp", exp (pi + 1) / (exp pi * realE))
        ]
      trans =
        [ ("e", realE), ("pi", pi), ("pi^e", pi ** realE)
        , ("pi*e", pi * realE), ("log pi", log pi), ("e^pi", realE ** pi)
        , ("nested sine", sin (pi + 2*sin realE))
        , ("rational function", (realE ** pi - pi ** realE) / log pi)
        , ("irrational angle from atan", atan (1/2) / pi)
        , ("algebraic exponent", 2 ** sqrt 2)
        , ("independent quadratic units", log (1+sqrt 2) / log (1+sqrt 3))
        , ("independent arguments", exp (sqrt 2) + realE)
        , ("small nonzero coefficient", 1 + 1e-100 * pi)
        , ("independent logs", log 12 / log 18)
        ]
  forM_ [(True,alg),(False,trans)] $ \(want,cases) ->
    forM_ cases $ \(label,x) -> do
      check ("isAlgebraic " ++ label) (isAlgebraic x == want)
      check ("isTranscendental " ++ label) (isTranscendental x == not want)
  forM_ [(True,["i","sqrt(-2)","exp(i*pi/7)","exp(log(2+3*i))"])
        ,(False,["log(-1)","pi+i","exp(i)","i*pi","2^i"])] $
    \(want,cases) -> forM_ cases $ \s -> do
      x <- either die pure (parseExpr s)
      check ("algebraic " ++ s) (algebraic x == Right want)
      check ("transcendental " ++ s) (transcendental x == Right (not want))
  check "undefined algebraic" (isLeft (algebraic (1/0)))
  check "undefined transcendental" (isLeft (transcendental (log 0)))

checkRationals :: IO ()
checkRationals = do
  let expect label x q = check ("asRational " ++ label) (asRational x == q)
      two = sqrt 2 * sqrt 2
  expect "sin(pi/6)" (sin (pi/6)) (Just (1/2))
  expect "sin(pi/4)" (sin (pi/4)) Nothing
  expect "sin(pi/1000)" (sin (pi/1000)) Nothing
  expect "cos(2*pi/3)" (cos (2*pi/3)) (Just (-1/2))
  expect "inverse sine" (sin (asin (1/3))) (Just (1/3))
  expect "double angle" (sin (2 * atan (1/2))) (Just (4/5))
  expect "sin(e)" (sin e) Nothing
  expect "pi+e" (pi + e) Nothing
  expect "squared root" two (Just 2)
  expect "dependent logs" (log 8 / log 4) (Just (3/2))
  expect "exp and log" (exp (log 7) / 3) (Just (7/3))
  expect "pi/pi" (pi/pi) (Just 1)
  expect "large denominator" (two / 1e30) (Just 2e-30)
  expect "offset and scale" (1/3 - two / 1e100) (Just (1/3 - 2e-100))
  expect "near rational" (1/3 + sqrt 2 * 1e-100) Nothing
  check "negative rational" (R.asRational (-7/19) == Just (-7/19))
  check "exact decimal places"
    (map finiteDecimalPlaces [0,two,1/40,-3/125,sin (pi/6),two / 1e100,1/3,pi ** e]
      == [Just 0,Just 0,Just 3,Just 3,Just 1,Just 100,Nothing,Nothing])

checkCanonical :: IO ()
checkCanonical = do
  let cases =
        [ ("cancellation", (pi*pi - 1)/(pi - 1), pi + 1, pi)
        , ("nested sine", sin (sin (pi/6)), sin (1/2), sin 1)
        , ("double angle", 2*sin e*cos e, sin (2*e), -sin (2*e))
        , ("root over pi", sqrt pi, sqrt (pi*pi*pi)/pi, -sqrt pi)
        , ("two roots", sqrt pi + sqrt e, sqrt e + sqrt pi, sqrt pi - sqrt e)
        , ("exp sum", exp (1 + pi), e * exp pi, exp pi)
        , ("log product", log 6, log 2 + log 3, log 3)
        , ("nested radical", sqrt (3 + 2*sqrt 2), 1 + sqrt 2, 1 - sqrt 2)
        , ("conjugates", sqrt (-2), i * sqrt 2, negate (sqrt (-2)))
        , ("generators", exp 1, e, pi)
        , ("principal log", log (exp (3*pi*i)), pi*i, 3*pi*i)
        ]
  forM_ cases $ \(label,x,y,z) -> check ("canonical " ++ label) $
    case canonicalForms [x,y,z] of
      Right [a,b,c] -> a == b && a /= c && show a == show b
        && canonicalForms [z,y,x] == Right [c,b,a]
      _ -> False
  let independent =
        [ ("cyclotomic", sin (pi/4), sqrt 2/2)
        , ("affine root", 3+4*sqrt 2, 3+sqrt 32)
        , ("nested root", sqrt (3+2*sqrt 2), 1+sqrt 2)
        , ("log ratio", log 8/log 4, 3/2)
        , ("polynomial gcd", ((pi+1)*(pi-1))/(pi-1), pi+1)
        ]
  forM_ independent $ \(label,x,y) -> check ("independent " ++ label) $
    case (canonicalForms [x],canonicalForms [y]) of
      (Right [a],Right [b]) -> a == b
      _ -> False
  check "empty batch" (canonicalForms [] == Right [])
  check "undefined in batch" (isLeft (canonicalForms [1, 1 / sin pi, 1]))

checkDecimals :: IO ()
checkDecimals = do
  let decimal x = show (x :: RealExpr)
      prefix n = take n . decimal
      two = sqrt 2 * sqrt 2
  check "lazy pi" (prefix 52 pi == "3.14159265358979323846264338327950288419716939937510")
  check "negative digits" (prefix 8 (-pi) == "-3.14159")
  check "negative fraction" (prefix 9 (-1/3) == "-0.333333")
  check "zero" (decimal (sin pi) == "0")
  check "negative integer" (decimal (-120) == "-120")
  check "negative decimal" (decimal (-3/8) == "-0.375")
  check "decimal boundary" (decimal (sin (pi/6)) == "0.5")
  check "integer boundary" (decimal two == "2")
  check "leading zeros" (decimal 1e-70 == "0." ++ replicate 69 '0' ++ "1")
  check "late cancellation" (decimal (two - 2 + 1e-70) == "0." ++ replicate 69 '0' ++ "1")
  check "zero blocks" (decimal (-sin (pi/6) - 1e-100) == "-0.5" ++ replicate 98 '0' ++ "1")
  check "just below integer" (decimal (two - 1e-80) == "1." ++ replicate 80 '9')
  check "late irrational" (prefix 87 (pi * 1e-80) == "0." ++ replicate 79 '0' ++ "314159")
  check "long stream" (drop 982 (prefix 1002 pi) == "66111959092164201989")
  forM_ [0, -3/8, 1/125, 1e-70, sqrt (9/16), sin (pi/6), sqrt 2 * sqrt 2] $ \x ->
    check "terminating" (isFiniteDecimal x)
  forM_ [1/3, -2/21, pi, realE, sqrt 2, sqrt (1/9), 2*pi/7] $ \x ->
    check "nonterminating" (not (isFiniteDecimal x))
  check "transcendental power" (not (isFiniteDecimal (pi ** realE)))
  check "equivalent forms of e" (not (isFiniteDecimal (exp (1/2) ^ (2 :: Int))))
  check "small terminating ratio" (isFiniteDecimal (sin (pi/6) / 1e100))
  check "exact prefix length" (terminatesWithin 3 (-1/8) && not (terminatesWithin 2 (-1/8)))
  check "exact sine length" (terminatesWithin 1 (sin (pi/6)))
  check "integer" (terminatesWithin 0 (sqrt 2 * sqrt 2))
  check "near integer" (not (terminatesWithin 50 (1+1e-100)))
  check "recurring" (not (terminatesWithin 1000 (1/3)))

main :: IO ()
main = do
  checkCReals
  checkRealExpr
  checkAlgebraicity
  checkRationals
  checkCanonical
  checkDecimals
  forM_ examples $ \(s,b,n,expected) -> do
    let actual = parseExpr s >>= \x -> renderExpr x b n
    check (s ++ " expected " ++ expected ++ ", got " ++ show actual) (actual == Right expected)
  forM_ [(True,equalities),(False,inequalities)] $ \(want,queries) ->
    forM_ queries $ \s -> check s $ case parseQuery s of
      Right (x,Just y) -> equivalent x y == Right want
      _ -> False
  forM_ undefinedInputs $ \s -> check s (isLeft (parseExpr s >>= defined))
  forM_ ["x","sin()","1 2","1/","π..","3e","1=2=3"] $ \s -> check s (isLeft (parseQuery s))
  check "ordering" (compareReal pi (355/113) == Right LT)
  check "complex ordering" (isLeft (compareReal i i))
  check "tiny positive" (compareReal (exp 1e-100) 1 == Right GT)
  let x = exp (sin (pi/1000))
  forM_ [e + x,x + e] $ \expr ->
    check "high-degree argument" (renderExpr expr 10 8 == Right "3.72142835")
  check "imaginary output" (renderExpr (log (-1)) 10 4 == Right "0.0000 + 3.1415*i")
  a :+ b <- either die pure (components (sqrt (3+4*i)))
  check "complex components" (map (\r -> renderApprox r 10 4) [a,b] ==
    [Right "2.0000",Right "1.0000"])
  check "floor negative" (renderExpr (-1/3) 10 5 == Right "-0.33334")
  check "invalid base" (isLeft (renderExpr pi 37 0))
  check "invalid precision" (isLeft (renderExpr pi 10 (-1)))
  p <- either die pure (toReal pi)
  q <- either die pure (toReal (355/113))
  check "coarse" (compareAt p q 8 == Nothing)
  check "fine" (compareAt p q 40 == Just LT)
  check "regular" (abs (approx p 250 - approx p 500) <= 2^^(-250::Int) + 2^^(-500::Int))
  check "1000 digits" (fmap (drop 982) (render p 10 1000) == Right "66111959092164201989")
  putStrLn ("Passed " ++ show (length examples) ++ " rendering examples and all computable real and oracle tests")
