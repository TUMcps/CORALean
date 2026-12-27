module

public import CORALean.ContSet.Taylm.Float.Operations.Basic

@[expose] public section

/-!
# `Taylm.bnbSearch`

The loop CORA's `optBnb` and `optBnbAdv` share: the pieces, boxes with bounds, refined until the
hull of the bounds settles. The two differ in the order of the boxes (`step`) and in the stopping
test (`stop`), of which the enclosure needs neither.

## Inputs
* `step` – the refinement of the pieces
* `stop` – the test, on the hull before and after a step

## Output
* the hull of the last bounds, none if the budget runs out before the test holds
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Taylm.bnbSearch (step : List ((Fin n → Interval 𝕋) × Interval 𝕋) →
    List ((Fin n → Interval 𝕋) × Interval 𝕋)) (stop : Interval 𝕋 → Interval 𝕋 → Bool) :
    (fuel : ℕ) → (l : List ((Fin n → Interval 𝕋) × Interval 𝕋)) → Option (Interval 𝕋)
  | 0, _ => none
  | fuel + 1, l =>
    let hull := fun l : List ((Fin n → Interval 𝕋) × Interval 𝕋) =>
      (⟨Taylm.listMin (fun p => p.2.inf) l, Taylm.listMax (fun p => p.2.sup) l⟩ : Interval 𝕋)
    let l' := step l
    if stop (hull l) (hull l') then some (hull l') else Taylm.bnbSearch step stop fuel l'

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
