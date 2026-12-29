module

public import CORALean.Global.LinProg.Certify.Operations.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real

@[expose] public section

/-!
# The largest coefficient is the maximum norm

`LinProg.rowSize` is the norm `max |aⱼ|` of the coefficients as real numbers.

## Inputs
* `n` – the number of coefficients
* `a` – the coefficients

## Hypotheses
* none

## Conclusion
* the largest magnitude is the maximum norm
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The fold is an entry or zero, and at least every entry. -/
private theorem LinProg.aux_foldr (l : List ℚ) : -- --- CONCL ---
    (l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l) ∧ 0 ≤ l.foldr max 0 ∧
      ∀ q ∈ l, q ≤ l.foldr max 0 := by -- --- PROOF ---
  induction l with
  | nil => simp
  | cons q l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [List.foldr_cons]
    refine ⟨?_, le_max_of_le_right h2, fun p hp => ?_⟩
    -- the larger one of the first entry and the rest
    · rcases max_cases q (l.foldr max 0) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact Or.inr List.mem_cons_self
      · exact h1.imp id (List.mem_cons_of_mem _)
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact le_max_left _ _
      · exact (h3 p hp).trans (le_max_right _ _)


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinProg.rowSize_eq_norm (n : ℕ) (a : Array 𝕋) : -- --- CONCL ---
    (rowSize n a : ℝ) = ‖fun j : Fin n => toReal (a.getD j zero)‖ := by -- --- PROOF ---
  obtain ⟨h1, h2, h3⟩ := aux_foldr ((List.range n).map fun j => |ToRat.toRat (a.getD j zero)|)
  refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg (Rat.cast_nonneg.mpr h2)).mpr fun j => ?_)
  -- the largest entry is one of the coefficients
  · rcases h1 with h | h
    · rw [rowSize, h, Rat.cast_zero]
      exact norm_nonneg _
    · obtain ⟨j, hj, hq⟩ := List.mem_map.mp h
      rw [rowSize, ← hq, Rat.cast_abs, ToRat.toReal_toRat]
      exact norm_le_pi_norm (fun j : Fin n => toReal (a.getD j zero)) ⟨j, List.mem_range.mp hj⟩
  -- and at least every one
  · have := h3 _ (List.mem_map.mpr ⟨j, List.mem_range.mpr j.isLt, rfl⟩)
    rw [← Rat.cast_le (K := ℝ), Rat.cast_abs, ToRat.toReal_toRat] at this
    exact this

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
