module

public import CORALean.ContSet.Taylm.Float.Operations.Basic

@[expose] public section

/-!
# A point of a box in the coordinates of the box

`t = m + r s` with `s` in the unit box, for the float midpoint and radius of the box: the radius
reaches both ends.

## Inputs
* `B` – box
* `t` – a point

## Hypotheses
* `ht` – the point lies in the box

## Conclusion
* a point of the unit box that the box's midpoint and radius map to the given one
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.exists_scaled_of_isInBox {B : Fin n → Interval 𝕋} {t : Vec ℝ n}
    (ht : Taylm.IsInBox B t) : -- --- CONCL ---
    ∃ s ∈ Real.Taylm.box n,
      (fun k => toReal (Taylm.boxMid B k) + toReal (Taylm.boxRad B k) * s k) = t
    := by -- --- PROOF ---
  -- the midpoint and radius reach both ends of the box
  have hr : ∀ k, toReal (B k).sup - toReal (Taylm.boxMid B k) ≤ toReal (Taylm.boxRad B k) ∧
      toReal (Taylm.boxMid B k) - toReal (B k).inf ≤ toReal (Taylm.boxRad B k) := by
    intro k
    have h1 := sub_le_subUp (B k).sup (Taylm.boxMid B k)
    have h2 := sub_le_subUp (Taylm.boxMid B k) (B k).inf
    simp only [Taylm.boxRad, toReal_maximum]
    exact ⟨le_trans h1 (le_max_left _ _), le_trans h2 (le_max_right _ _)⟩
  -- the normalized coordinates of `t`
  set s : Vec ℝ n := fun k =>
    if toReal (Taylm.boxRad B k) = 0 then 0
    else (t k - toReal (Taylm.boxMid B k)) / toReal (Taylm.boxRad B k) with hs_def
  have hts : (fun k => toReal (Taylm.boxMid B k) + toReal (Taylm.boxRad B k) * s k) = t := by
    funext k
    simp only [s]
    split_ifs with h0
    · have := ht k
      have := hr k
      rw [h0] at this
      linarith [(ht k).1, (ht k).2]
    · field_simp
      ring
  -- and they lie in the normalized box
  have hs : s ∈ Real.Taylm.box n := by
    intro k
    simp only [s]
    split_ifs with h0
    · simp
    · have h := ht k
      have h' := hr k
      have hr0 : 0 < toReal (Taylm.boxRad B k) :=
        lt_of_le_of_ne (by linarith [h.1, h.2, h'.1]) (Ne.symm h0)
      rw [abs_div, abs_of_pos hr0, div_le_one hr0, abs_le]
      constructor <;> linarith [h.1, h.2, h'.1, h'.2]
  exact ⟨s, hs, hts⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
