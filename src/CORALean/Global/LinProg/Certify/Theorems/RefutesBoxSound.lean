module

public import CORALean.Global.Float.Interfaces
public import CORALean.Global.LinProg.Certify.Operations.RefutesBox
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A refuted box holds no point that meets the specification

Every point of the box lies in the unsafe set, or none lies in the safe one: the value of a row at
the point is between its ends over the box.

## Inputs
* `H` – the rows of the set
* `isUnsafe` – whether the set is to be avoided, else it is the safe one
* `lo` – the lower ends of the box
* `hi` – the upper ends of the box
* `x` – a point

## Hypotheses
* `h` – the box is refuted
* `hx` – the point lies in the box

## Conclusion
* the point is in the unsafe set, or out of the safe one
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The value of a row at a point of the box is between its ends. -/
private theorem aux_row (a : Array 𝕋) {lo hi : Fin n → ℚ} {x : Vec ℝ n}
    (hx : ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i) : -- --- CONCL ---
    ((HalfspaceRows.step_lower a lo hi : ℚ) : ℝ) ≤ HalfspaceRows.rowValue a x ∧
      HalfspaceRows.rowValue a x ≤
        ((HalfspaceRows.step_upper a lo hi : ℚ) : ℝ) := by -- --- PROOF ---
  unfold HalfspaceRows.step_lower HalfspaceRows.step_upper HalfspaceRows.rowValue
  rw [Rat.cast_sum, Rat.cast_sum]
  constructor
  · refine Finset.sum_le_sum fun j _ => ?_
    push_cast [ToRat.toReal_toRat]
    rcases le_total 0 (toReal (a.getD j zero)) with hs | hs
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hx j).1 hs)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hx j).2 hs)
  · refine Finset.sum_le_sum fun j _ => ?_
    push_cast [ToRat.toReal_toRat]
    rcases le_total 0 (toReal (a.getD j zero)) with hs | hs
    · exact (mul_le_mul_of_nonneg_left (hx j).2 hs).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left (hx j).1 hs).trans (le_max_left _ _)

/-- An order of rationals that stand for stored numbers, over the reals. -/
private theorem aux_cast {b : 𝕋} {r : ℚ} :
    ((r ≤ ToRat.toRat b) → (r : ℝ) ≤ toReal b) ∧ ((ToRat.toRat b < r) → toReal b < (r : ℝ)) ∧
      ((r < ToRat.toRat b) → (r : ℝ) < toReal b) := by
  rw [← ToRat.toReal_toRat b]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem HalfspaceRows.refutesBox_sound {H : HalfspaceRows 𝕋} {isUnsafe : Bool}
    {lo hi : Fin n → ℚ} (h : H.refutesBox isUnsafe lo hi = true) {x : Vec ℝ n}
    (hx : ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i) : -- --- CONCL ---
    if isUnsafe then x ∈ H.toSet n else x ∉ H.toSet n := by -- --- PROOF ---
  unfold HalfspaceRows.refutesBox at h
  cases isUnsafe
  · simp only [Bool.false_eq_true, if_false, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      decide_eq_true_eq] at h ⊢
    rintro ⟨hA, hE⟩
    rcases h with ⟨i, hi, hlt⟩ | ⟨i, hi, hlt⟩
    · exact absurd (((aux_cast.2.1 hlt).trans_le (aux_row _ hx).1).trans_le (hA i hi))
        (lt_irrefl _)
    · have he := hE i hi
      rcases hlt with hlt | hlt
      · exact absurd (((aux_cast.2.1 hlt).trans_le (aux_row _ hx).1).trans_eq he) (lt_irrefl _)
      · exact absurd (he.symm.trans_lt ((aux_row _ hx).2.trans_lt (aux_cast.2.2 hlt)))
          (lt_irrefl _)
  · simp only [if_true, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
      Array.isEmpty_iff] at h ⊢
    refine ⟨fun i hi => (aux_row _ hx).2.trans (aux_cast.1 (h.2 i hi)), fun i hi => ?_⟩
    simp [h.1] at hi

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
