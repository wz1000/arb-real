module CRealTests (checkCReals) where

import Control.Exception (ErrorCall, evaluate, try)
import Control.Monad (forM_, unless)
import Data.Either (isLeft)
import Data.Ratio ((%))
import System.Exit (die)

import ArbReal.CReal

checkCReals :: IO ()
checkCReals = do
  let check label ok = unless ok (die ("CReal: " ++ label))
      unit n = 1 % 2^(n :: Int)
      liouville n = sum (map unit (takeWhile (<=n) (scanl1 (*) [1..])))
      x = fromApprox liouville
      y = limit (fromRational . liouville)
      zero = fromApprox unit
      one = 1 + zero
      near n z = abs (approx z n) <= unit n
  forM_ [0,7,16,31,112,750] $ \n -> do
    check "Cauchy name" (abs (approx x n - liouville n) <= 2 * unit n)
    check "limit" (near n (x-y))
    check "product" (near n ((x+1)*(x-1) - x*x + 1))
  forM_ [8,50,160] $ \n -> do
    check "domain endpoints" (all (near n)
      [sqrt zero, acosh one, asin one - pi/2, acos (-one) - pi, zero ** (1/2),
       tanh (zero-zero), asinh (zero-zero)])
    check "elementary functions" (all (near n)
      [sin pi, log (exp x) - x, asinh (sinh (-x)) + x, atanh (tanh x) - x,
       tan (pi/4) - 1, sqrt 2 ** sqrt 2 - 2 ** (sqrt 2/2)])
  check "integer exponent" (approx ((-2) ** (-3)) 20 == (-1)%8)
  check "large argument" (near 100 (1 + tanh (-1e20)))
  check "overlap" (compareAt x y 128 == Nothing)
  check "separation" (compareAt x (x + 1/1024) 20 == Just LT)
  check "digit boundary" (renderApprox one 10 12 == Right "1.000000000000")
  check "hexadecimal" (renderApprox (-pi) 16 8 == Right "-3.243f6a89")
  check "invalid precision" (isLeft (renderApprox x 10 (-1)))
  check "invalid radix" (isLeft (renderApprox x 37 1))
  forM_ [1/0, log 0, sqrt (-1), acosh (-2), 0 ** 0] $ \bad -> do
    result <- try @ErrorCall (evaluate (approx bad 20))
    check "domain error" (isLeft result)
