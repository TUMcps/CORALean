module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprTerms

@[expose] public section

/-!
# Whether an expression is an operation that is not multiplied out

A quotient whose divisor is no number, a power that is not from 0 to 16, or a function such as
`sin`. As CORA.cpp's `aux_is_atom`.

## Inputs
* `n` – number of states
* `m` – number of inputs

## Output
* for an expression whether `DynExpr.terms` takes the whole of it for a variable
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def DynExpr.isAtom (n m : ℕ) : DynExpr 𝕋 → Bool
  | .zero | .one | .const _ | .x _ | .u _ | .add _ _ | .sub _ _ | .mul _ _ | .neg _ => false
  -- the reciprocal has terms only for a number
  | .div _ b => ((DynExpr.div .one b).terms n m []).isNone
  | .pow _ k => !(0 ≤ k ∧ k ≤ 16 : Bool)
  | _ => true

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
