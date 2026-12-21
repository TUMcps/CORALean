module

public import CORALean.Global.LinProg.Certify.Operations.Basic
public import CORALean.Global.Float.Interfaces
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# What a program of CORA.cpp's solver means over ℝ

The real points of the program `Aineq x ≤ bineq`, `Aeq x = beq`, `lb ≤ x ≤ ub`, its arrays read as
`linprogFloat` reads them: `Aineq` and `Aeq` row-major with `n` columns, an empty matrix meaning no
rows (`rowsIneq`, `rowsEq`), an empty `lb` or `ub` meaning no bounds and a bound that is not finite
meaning none (`lowerAt`, `upperAt`), a missing entry `zero`. The stored values are read through
`toReal`.

## Inputs
* `lp` – the program

## Output
* the set of its real points
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

namespace LinProg

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The real points of the program: every row and every finite bound holds. -/
def Feasible (lp : LinProg 𝕋) : Set (Fin lp.n → ℝ) :=
  {x | (∀ i : Fin lp.rowsIneq,
      ∑ j : Fin lp.n, toReal (lp.ineqAt i j) * x j ≤ toReal (lp.bineq.getD i zero)) ∧
    (∀ i : Fin lp.rowsEq,
      ∑ j : Fin lp.n, toReal (lp.eqAt i j) * x j = toReal (lp.beq.getD i zero)) ∧
    ∀ j : Fin lp.n, (∀ l, lp.lowerAt j = some l → toReal l ≤ x j) ∧
      ∀ u, lp.upperAt j = some u → x j ≤ toReal u}

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
