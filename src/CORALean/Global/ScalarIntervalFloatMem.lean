module

public import CORALean.Global.ScalarIntervalFloat
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# CORA.cpp's interval of two scalars encloses the exact result

## Inputs
* `a` – first interval
* `b` – second interval
* `x` – member of the first interval
* `y` – member of the second interval

## Hypotheses
* `hx` – `x` lies in `a`
* `hy` – `y` lies in `b`

## Conclusion
* the sum and the product of `x` and `y` lie in the intervals computed
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

open SoundFloatArithmetic Set

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A corner from below and from above, the shortcut for a factor `0` exact. -/
private theorem aux_scalarCorner (u v : 𝕋) : -- --- CONCL ---
    toReal (if (le u zero && le zero u) || (le v zero && le zero v) then zero
        else mulDown u v) ≤ toReal u * toReal v ∧
      toReal u * toReal v ≤ toReal (if (le u zero && le zero u) || (le v zero && le zero v)
        then zero else mulUp u v) := by -- --- PROOF ---
  -- a float that is below and above zero is zero
  have h0 : ∀ w : 𝕋, (le w zero && le zero w) = true → toReal w = 0 := by
    intro w hw
    rw [Bool.and_eq_true] at hw
    have h1 := toReal_le_of_le hw.1
    have h2 := toReal_le_of_le hw.2
    rw [toReal_zero] at h1 h2
    exact le_antisymm h1 h2
  by_cases h : ((le u zero && le zero u) || (le v zero && le zero v)) = true
  · rw [if_pos h, if_pos h, toReal_zero]
    rw [Bool.or_eq_true] at h
    rcases h with h | h <;> simp [h0 _ h]
  · rw [if_neg h, if_neg h]
    exact ⟨mulDown_le_mul _ _, mul_le_mulUp _ _⟩


-- =======================================  MAIN THEOREM  ======================================= --

/-- The sum of two members lies in the sum. -/
theorem scalarPlusFloat_mem {a b : 𝕋 × 𝕋} {x y : ℝ} (hx : x ∈ Icc (toReal a.1) (toReal a.2))
    (hy : y ∈ Icc (toReal b.1) (toReal b.2)) :
    x + y ∈ Icc (toReal (scalarPlusFloat a b).1) (toReal (scalarPlusFloat a b).2) := by
  exact ⟨(addDown_le_add _ _).trans (add_le_add hx.1 hy.1),
    (add_le_add hx.2 hy.2).trans (add_le_addUp _ _)⟩

/-- The product of two members lies in the product. -/
theorem scalarTimesFloat_mem {a b : 𝕋 × 𝕋} {x y : ℝ} (hx : x ∈ Icc (toReal a.1) (toReal a.2))
    (hy : y ∈ Icc (toReal b.1) (toReal b.2)) : -- --- CONCL ---
    x * y ∈ Icc (toReal (scalarTimesFloat a b).1)
      (toReal (scalarTimesFloat a b).2) := by -- --- PROOF ---
  -- each corner enclosed, and the hull of the four
  have hcorner := aux_scalarCorner (𝕋 := 𝕋)
  simp only [scalarTimesFloat, scalarHullFloat, toReal_minimum, toReal_maximum, mem_Icc,
    min_le_iff, le_max_iff]
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  -- the product is monotone in each factor, the direction given by the sign of the other
  constructor
  -- the lower end: a corner from below is at most `x y`
  · rcases le_total 0 x with h0 | h0
    · rcases le_total 0 (toReal b.1) with h1 | h1
      · exact Or.inl (Or.inl (Or.inl ((hcorner a.1 b.1).1.trans
          ((mul_le_mul_of_nonneg_right hx1 h1).trans (mul_le_mul_of_nonneg_left hy1 h0)))))
      · exact Or.inl (Or.inr ((hcorner a.2 b.1).1.trans
          ((mul_le_mul_of_nonpos_right hx2 h1).trans (mul_le_mul_of_nonneg_left hy1 h0))))
    · rcases le_total 0 (toReal b.2) with h1 | h1
      · exact Or.inl (Or.inl (Or.inr ((hcorner a.1 b.2).1.trans
          ((mul_le_mul_of_nonneg_right hx1 h1).trans (mul_le_mul_of_nonpos_left hy2 h0)))))
      · exact Or.inr ((hcorner a.2 b.2).1.trans
          ((mul_le_mul_of_nonpos_right hx2 h1).trans (mul_le_mul_of_nonpos_left hy2 h0)))
  -- the upper end: `x y` is at most a corner from above
  · rcases le_total 0 x with h0 | h0
    · rcases le_total 0 (toReal b.2) with h1 | h1
      · exact Or.inr (((mul_le_mul_of_nonneg_left hy2 h0).trans
          (mul_le_mul_of_nonneg_right hx2 h1)).trans (hcorner a.2 b.2).2)
      · exact Or.inl (Or.inl (Or.inr (((mul_le_mul_of_nonneg_left hy2 h0).trans
          (mul_le_mul_of_nonpos_right hx1 h1)).trans (hcorner a.1 b.2).2)))
    · rcases le_total 0 (toReal b.1) with h1 | h1
      · exact Or.inl (Or.inr (((mul_le_mul_of_nonpos_left hy1 h0).trans
          (mul_le_mul_of_nonneg_right hx2 h1)).trans (hcorner a.2 b.1).2))
      · exact Or.inl (Or.inl (Or.inl (((mul_le_mul_of_nonpos_left hy1 h0).trans
          (mul_le_mul_of_nonpos_right hx1 h1)).trans (hcorner a.1 b.1).2)))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
