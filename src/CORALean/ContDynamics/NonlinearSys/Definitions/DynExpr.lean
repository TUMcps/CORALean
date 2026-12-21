module

@[expose] public section

/-!
# A nonlinear system's dynamics as a tree

The oracle's dynamics tree (`nonlinearSys.*`, `neurNetContrSys.reach`) as data: the states `x_i`,
the inputs `u_j`, the constants `0`, `1` and `c`, the four operations, the negation, sin, cos,
exp, the root, log, tan, atan and the integer power. Its derivative is `DynExprDiff.lean`'s, its
range over a box `DynExprEncloseFloat.lean`'s, its real value `DynExprEval.lean`'s.
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- A dynamics tree over the scalar `𝕋`: variables `x_i`, inputs `u_j`, constants and the
operations of the wire format. -/
inductive DynExpr (𝕋 : Type) where
  | zero | one
  | const (c : 𝕋)
  | x (i : Nat)
  | u (j : Nat)
  | add (a b : DynExpr 𝕋)
  | sub (a b : DynExpr 𝕋)
  | mul (a b : DynExpr 𝕋)
  | div (a b : DynExpr 𝕋)
  | neg (a : DynExpr 𝕋)
  | sin (a : DynExpr 𝕋)
  | cos (a : DynExpr 𝕋)
  | exp (a : DynExpr 𝕋)
  | sqrt (a : DynExpr 𝕋)
  | log (a : DynExpr 𝕋)
  | tan (a : DynExpr 𝕋)
  | atan (a : DynExpr 𝕋)
  | pow (a : DynExpr 𝕋) (k : Int)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
