module

public import CORALean.Global.LinProg.Certify.Definitions.RowsEnlarged

@[expose] public section

/-!
# Two sets of halfspaces that agree up to a tolerance

Each polytope lies in the other one with its rows enlarged by the tolerance
(`HalfspaceRows.enlarged`): the same set at `t = 0`.

## Inputs
* `t` – the tolerance
* `P` – the rows of the first polytope
* `S` – the rows of the second polytope

## Output
* as many coordinates, and each polytope in the other one with its rows enlarged
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- As many coordinates, and each polytope in the other one with its rows enlarged by `t`. -/
def HalfspaceRows.IsWithin (t : ℝ) (P S : HalfspaceRows 𝕋) : Prop :=
  P.n = S.n ∧ P.toSet P.n ⊆ S.enlarged t P.n ∧ S.toSet P.n ⊆ P.enlarged t P.n

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
