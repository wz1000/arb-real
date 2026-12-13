module ArbReal.Field
  ( Field, emptyField, tower, basis, insertGenerator, normal, algebraicOverQ
  , independentPowers
  ) where

import Data.Complex (Complex((:+)))
import Data.IntMap.Lazy (IntMap)
import qualified Data.IntMap.Lazy as IM
import qualified Data.IntSet as IS
import qualified Data.List as L
import qualified Data.Map.Strict as M
import Data.Ratio (denominator, numerator)

import ArbReal.Algebraic
import ArbReal.Polynomial
import ArbReal.Tower

data Field = Field
  { tower :: Tower
  , basis :: [Direction]
  , powers :: IntMap (Integer,Fraction)
  }

emptyField :: Field
emptyField = Field initial (extend [] 0 Free) IM.empty

algebraicOverQ :: Field -> [Fraction] -> Bool
algebraicOverQ field xs
  | all (\x -> asRational x /= Nothing) xs = True
  | otherwise = all (\d -> all (isZero (tower field) . differentiate d) xs) (basis field)

-- X^n = p(t) has degree n over the free coordinates if t is free and
-- gcd(n,deg p) = 1. Distinct t's keep these power bases independent.
independentPowers :: Field -> [Int] -> Bool
independentPowers field js = go IS.empty (filter (`IS.notMember` free) js)
  where
    free = IS.fromList [fst (IM.findMin d) | d <- basis field]
    go _ [] = True
    go used (j:rest)
      | Just (n,a) <- IM.lookup j (powers field)
      , C (1 :+ 0) <- denominatorP a
      , P k cs <- numeratorP a
      , IS.member k free, IS.notMember k used
      , all constant cs, gcd n (fst (M.findMax cs)) == 1 =
          go (IS.insert k used) rest
      | otherwise = False
    constant C{} = True
    constant _ = False

insertGenerator :: Generator -> Field -> (Fraction,Field)
insertGenerator request field = case IM.lookup j candidate of
  Nothing -> (z,field)
  Just g -> case extension candidate ds j g of
    Free -> keep Free Nothing
    ext@(Radical n a) -> install ext n a
    ext@(Product terms) ->
      let n = L.foldl' lcm 1 (map (denominator . fst) terms)
          ks = [(numerator (k * fromInteger n),v) | (k,v) <- terms]
          a = L.foldl' (.*.) (rational 1) [power v k | (k,v) <- ks]
      in if any ((> 4096) . abs . fst) ks
         then keep ext Nothing
         else install ext n a
  where
    ds = basis field
    j = IM.size (tower field)
    (z,candidate) = adjoin request (tower field)
    keep ext rule = (z, Field candidate (extend ds j ext) rules)
      where rules = maybe (powers field) (\r -> IM.insert j r (powers field)) rule
    install _ 1 a = (normal field (reduceFraction (z ./. variable j) .*. a),field)
    install ext n a = keep ext (Just (n,normal field a))

-- Substitute powers from the top of the tower down. The right-hand
-- side of each binomial uses only earlier generators.
normal :: Field -> Fraction -> Fraction
normal field x = reduceFraction (L.foldl' reduce x (IM.toDescList (powers field)))
  where
    reduce f (j,(n,a)) = lower (numeratorP f) ./. lower (denominatorP f)
      where
        lower (P k m)
          | k > j = M.foldlWithKey' (\s e c -> s .+. lower c .*. power (variable k) e) (rational 0) m
          | k == j && fst (M.findMax m) >= n =
              L.foldl' (.+.) (rational 0)
                [ fromPoly c .*. power a q .*. power (variable j) r
                | (e,c) <- M.toList m, let (q,r) = e `divMod` n ]
        lower p = fromPoly p
