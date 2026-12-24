module

public import CORALean.NN.Operations.SetBasedNetOuterBox
public import CORALean.NN.Theorems.SetBasedNetHoldsOnBoxesMono

@[expose] public section

/-!
# A verdict on the boxes of the bounds is one on the property's

`SetBasedNet.outerBox` contains the property's box, whatever the rounding does.

## Inputs
* `round32` – rounding to the dtype of the search
* `lo` – lower ends of the boxes, one per case
* `hi` – upper ends of the boxes
* `Q` – what to hold of a case and an input

## Hypotheses
* `h` – the claim holds on the boxes of the bounds

## Conclusion
* the claim holds on the boxes of the property
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.holdsOnBoxes_of_outerBox (round32 : 𝕋 → 𝕋) {lo hi : List (Vec 𝕋 n)}
    {Q : ℕ → Vec ℝ n → Prop}
    (h : HoldsOnBoxes ((lo.zip hi).map fun b => (outerBox round32 b.1 b.2).1)
      ((lo.zip hi).map fun b => (outerBox round32 b.1 b.2).2) Q) : -- --- CONCL ---
    HoldsOnBoxes lo hi Q := by -- --- PROOF ---
  refine h.mono fun c l u hl hu => ?_
  have hb : (lo.zip hi)[c]? = some (l, u) := by
    rw [List.getElem?_zip_eq_some]; exact ⟨hl, hu⟩
  refine ⟨_, _, by rw [List.getElem?_map, hb]; rfl, by rw [List.getElem?_map, hb]; rfl,
    fun j => ?_⟩
  simp only [outerBox, toReal_minimum, toReal_maximum]
  exact ⟨min_le_left _ _, le_max_left _ _⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
