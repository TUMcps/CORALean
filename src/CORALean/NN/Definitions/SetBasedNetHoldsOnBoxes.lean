module

public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# A claim on the box of every case

What a verdict says: `Q c z` for every input `z` of the box of every case `c`. For `verified` it is
that every unsafe polytope of the case has a row above the margin at the output of `z`
(`SetBasedNet.verify_verified` and the theorems of the other runs).

## Inputs
* `lo` – lower ends of the boxes, one per case
* `hi` – upper ends of the boxes
* `Q` – what to hold of a case and an input

## Output
* whether the claim holds on every box
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `Q c z` for every input `z` of the box of every case `c`. -/
def SetBasedNet.HoldsOnBoxes (lo hi : List (Vec 𝕋 n)) (Q : ℕ → Vec ℝ n → Prop) : Prop :=
  ∀ (c : ℕ) (l u : Vec 𝕋 n), lo[c]? = some l → hi[c]? = some u →
    ∀ z : Vec ℝ n, (∀ j, toReal (l j) ≤ z j ∧ z j ≤ toReal (u j)) → Q c z

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
