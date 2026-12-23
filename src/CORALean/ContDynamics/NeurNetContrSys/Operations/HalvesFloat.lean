module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.Tensor

@[expose] public section

/-!
# The two halves of a box of verify

CORA.cpp's `aux_halves` (`verify.cpp`): the box `(lo, hi)` cut at the middle `(lo_d + hi_d) · 0.5`
of dimension `d`, both rounded up, the lower half first.

## Inputs
* `lo` – lower ends of the box
* `hi` – upper ends of the box
* `d` – dimension of the cut

## Output
* the two boxes `(lo, hi)`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The two halves of the box cut at the middle of dimension `d`. -/
def NeurNetContrSys.halvesFloat (lo hi : Vec 𝕋 n) (d : ℕ) :
    (Vec 𝕋 n × Vec 𝕋 n) × (Vec 𝕋 n × Vec 𝕋 n) :=
  let cut (v : Vec 𝕋 n) : Vec 𝕋 n := fun i =>
    if i.val = d then mulUp (addUp (lo i) (hi i)) (half one) else v i
  ((lo, cut hi), (cut lo, hi))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
