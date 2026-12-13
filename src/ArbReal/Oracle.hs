module ArbReal.Oracle
  ( equivalent, compareReal, defined, toReal, toExact, components, renderExpr
  , algebraic, transcendental, Canonical, canonicalForms
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, evalStateT, gets, get, modify', runStateT)
import Data.Complex (Complex((:+)))
import Data.List (find)
import qualified Data.Map.Strict as M

import ArbReal.Bounds (bounds, enclose)
import ArbReal.Canonical (Canonical, canonical)
import ArbReal.Eval
import ArbReal.Expr
import ArbReal.Field
import ArbReal.Interval (Interval(..))
import ArbReal.Polynomial
import ArbReal.CReal (CReal, render)
import ArbReal.Exact
import ArbReal.Tower

data Cache = Cache
  { expressions :: M.Map Expr Value
  , applications :: M.Map (Term (Fraction,Fraction)) Value
  , representatives :: M.Map Fraction Fraction
  , candidates :: [(Fraction,Maybe Interval)]
  }

type Build = StateT Cache Eval

empty :: Cache
empty = Cache M.empty M.empty M.empty []

-- Only exact equality can identify two branches. Enclosures reject
-- candidates cheaply and never decide a match.
intern :: Fraction -> Build Fraction
intern x = do
  field <- lift get
  cache <- get
  let y = normal field x
      t = tower field
      range = enclose (bounds 48 t) y
      overlap (Just (I a b)) (Just (I c d)) = a <= d && c <= b
      overlap _ _ = True
      same (z,r) = overlap range r && isZero t (y .-. z)
      save v rest = do
        modify' (\c -> c { representatives = M.insert y v (representatives c)
                         , candidates = rest })
        pure v
  case M.lookup y (representatives cache) of
    Just v -> pure v
    Nothing -> case find same (candidates cache) of
      Just (v,_) -> save v (candidates cache)
      Nothing -> save y ((y,range):candidates cache)

build :: Expr -> Build Value
build expr@(Expr term) = do
  cached <- gets (M.lookup expr . expressions)
  case cached of
    Just v -> pure v
    Nothing -> do
      node <- traverse build term
      let key = fmap (\(a :+ b) -> (a,b)) node
      known <- gets (M.lookup key . applications)
      v <- case known of
        Just result -> pure result
        Nothing -> lift (apply node) >>= traverse intern
      modify' (\c -> c { expressions = M.insert expr v (expressions c)
                       , applications = M.insert key v (applications c) })
      pure v

run :: Build a -> Either String (a,Field)
run action = runStateT (evalStateT action empty) emptyField

evaluate :: Expr -> Either String (Value,Field)
evaluate = run . build

-- | Structural keys relative to one common, deterministically ordered tower.
canonicalForms :: [Expr] -> Either String [Canonical]
canonicalForms xs = do
  (values,field) <- run (traverse build (M.fromList [(x,x) | x <- xs]))
  pure (canonical field (map (values M.!) xs))

defined :: Expr -> Either String ()
defined x = () <$ evaluate x

-- Classification assumes the complex Schanuel inequality.
algebraic :: Expr -> Either String Bool
algebraic x = do
  (a :+ b,field) <- evaluate x
  pure (algebraicOverQ field [a,b])

transcendental :: Expr -> Either String Bool
transcendental = fmap not . algebraic

equivalent :: Expr -> Expr -> Either String Bool
equivalent x y = fst <$> run ((==) <$> build x <*> build y)

compareReal :: Expr -> Expr -> Either String Ordering
compareReal x y = fst <$> run (do
  u <- build x
  v <- build y
  lift $ do
    a <- checkReal u
    b <- checkReal v
    compareF (a .-. b))

toReal :: Expr -> Either String CReal
toReal = fmap computable . toExact

toExact :: Expr -> Either String Exact
toExact x = do
  (v,field) <- run (build x >>= lift . checkReal)
  pure (fromField field v)

components :: Expr -> Either String (Complex CReal)
components x = do
  (z,field) <- evaluate x
  pure (fmap (computable . fromField field) z)

renderExpr :: Expr -> Int -> Int -> Either String String
renderExpr x base places = do
  (a :+ b,field) <- evaluate x
  re <- render (computable (fromField field a)) base places
  case signReal (tower field) b of
    EQ -> pure re
    s -> do
      im <- render (computable (fromField field b)) base places
      pure (re ++ (if s == LT then " - " ++ drop 1 im else " + " ++ im) ++ "*i")
