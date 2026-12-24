module

public import CORALean.NN.Definitions.SetBasedNetHoldsOnBoxes

@[expose] public section

/-!
# A claim on larger boxes

A verdict on boxes that contain those of the property is one on the property.

## Inputs
* `lo` – lower ends of the boxes, one per case
* `hi` – upper ends of the boxes
* `lo'` – lower ends of the larger boxes
* `hi'` – upper ends of the larger boxes
* `Q` – what to hold of a case and an input

## Hypotheses
* `h` – the claim holds on the larger boxes
* `hb` – every box lies in the larger one of its case

## Conclusion
* the claim holds on the boxes
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.HoldsOnBoxes.mono {lo hi lo' hi' : List (Vec 𝕋 n)} {Q : ℕ → Vec ℝ n → Prop}
    (h : HoldsOnBoxes lo' hi' Q)
    (hb : ∀ (c : ℕ) (l u : Vec 𝕋 n), lo[c]? = some l → hi[c]? = some u →
      ∃ l' u', lo'[c]? = some l' ∧ hi'[c]? = some u' ∧
        ∀ j, toReal (l' j) ≤ toReal (l j) ∧ toReal (u j) ≤ toReal (u' j)) : -- --- CONCL ---
    HoldsOnBoxes lo hi Q := by -- --- PROOF ---
  intro c l u hl hu z hz
  obtain ⟨l', u', hl', hu', hc⟩ := hb c l u hl hu
  exact h c l' u' hl' hu' z fun j => ⟨(hc j).1.trans (hz j).1, (hz j).2.trans (hc j).2⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
