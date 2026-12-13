module ArbReal
  ( module ArbReal.CReal, module ArbReal.Expr, module ArbReal.Oracle
  , module ArbReal.RealExpr, realE
  ) where

import ArbReal.CReal hiding (withFloor)
import ArbReal.Expr hiding (arithmeticParser, variableName)
import ArbReal.Oracle hiding (toExact)
import ArbReal.RealExpr hiding (e)

realE :: RealExpr
realE = e
