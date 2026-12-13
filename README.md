```hs
ghci> :module Prelude ArbReal Data.Complex
ghci> pi ** sqrt 2 :: RealExpr
5.04749726737091112617364059638277054299670013274813...
ghci> let a = pi ** e :: RealExpr
ghci> let b = e ** pi :: RealExpr
ghci> a
22.45915771836104547342715220454373502758931513399669...
ghci> b
23.14069263277926900572908636794854738026610624260021...
ghci> a - b
-0.68153491441822353230193416340481235267679110860351...
ghci> map isTranscendental [a, b, a-b, pi ** sqrt 2]
[True,True,True,True]
ghci> (log a - log b + pi) / (8 * e * log pi)
0.125
ghci> map asRational [sin (pi/6), sin (pi/4), sin (2*atan (1/2)), log 8 / log 4]
[Just (1 % 2),Nothing,Just (4 % 5),Just (3 % 2)]
ghci> Right (u :+ v) <- pure (components (sqrt (3+4*i)))
ghci> approx u 80 :+ approx v 80
2 % 1 :+ 1 % 1
ghci> equivalent (exp (i*pi/3)^2 - exp (i*pi/3) + 1) 0
Right True
ghci> Right [p,q,r] <- pure (canonicalForms [sin (sin (pi/6)), sin (1/2), sin 1])
ghci> (p == q, p == r)
(True,False)
ghci> let x = fromApprox (\n -> sum [1 / 10^k | k <- takeWhile (<= n) (scanl1 (*) [1..])])
ghci> map (compareAt x 0.110001) [60,96]
[Nothing,Just GT]
ghci> let z = limit (\n -> sum (take (n+2) (scanl (/) 1 (map fromInteger [1..]))))
ghci> compareAt (log z) 1 256
Nothing
```
