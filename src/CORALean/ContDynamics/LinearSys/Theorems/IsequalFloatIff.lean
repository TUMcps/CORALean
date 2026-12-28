module

public import CORALean.ContDynamics.LinearSys.Operations.IsequalFloat
public import CORALean.ContDynamics.LinearSys.Definitions.FieldWithin
public import CORALean.Global.Float.Instances.Real.Instances

@[expose] public section

/-!
# `isequal` answers whether every field is within the tolerance

At `ℝ` and a tolerance that is not negative, `LinearSys.isequalFloat` returns `true` exactly if the
two objects agree field by field in the sense of `LinearSys.IsFieldWithin`.

## Inputs
* `tol` – tolerance
* `x` – fields of the first object
* `y` – fields of the second

## Hypotheses
* `tol_nonneg` – the tolerance is not negative

## Conclusion
* `true` iff every field agrees within `tol`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- One entry: CORA.cpp's three tests are MATLAB's two. -/
private theorem LinearSys.aux_within {tol : ℝ} (tol_nonneg : 0 ≤ tol)
    (a b : ℝ) : -- --- CONCL ---
    LinearSys.step_withinFloat tol a b = true ↔
      |a - b| ≤ tol ∨ |a - b| ≤ tol * min |a| |b| := by -- --- PROOF ---
  -- the generic operations are the exact ones
  have abs_eq : ∀ x : ℝ, max x (-x) = |x| := fun x => rfl
  change (@Decidable.decide (max (a + -b) (-(a + -b)) ≤ tol) _ ||
    (!(@Decidable.decide (min (max a (-a)) (max b (-b)) ≤ 0) _) &&
      @Decidable.decide (max (a + -b) (-(a + -b)) / min (max a (-a)) (max b (-b)) ≤ tol) _) ||
    (@Decidable.decide (a ≤ b) _ && @Decidable.decide (b ≤ a) _)) = true ↔ _
  simp only [abs_eq, ← sub_eq_add_neg, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_le]
  -- equal entries have no difference
  have eq_case : a ≤ b ∧ b ≤ a → |a - b| ≤ tol := fun h => by
    rw [le_antisymm h.1 h.2, sub_self, abs_zero]
    exact tol_nonneg
  constructor
  · rintro ((h | ⟨hm, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ((div_le_iff₀ hm).1 h)
    · exact Or.inl (eq_case h)
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · rcases (le_min (abs_nonneg a) (abs_nonneg b)).lt_or_eq with hm | hm
      · exact Or.inl (Or.inr ⟨hm, (div_le_iff₀ hm).2 h⟩)
      -- without a magnitude the relative test bounds the difference by zero
      · rw [← hm, mul_zero] at h
        exact Or.inl (Or.inl (h.trans tol_nonneg))

/-- One field. -/
private theorem LinearSys.aux_field {tol : ℝ} (tol_nonneg : 0 ≤ tol)
    (a b : Option (Σ r c : ℕ, Fin r → Fin c → ℝ)) : -- --- CONCL ---
    LinearSys.step_fieldFloat tol a b = true ↔
      LinearSys.IsFieldWithin tol a b := by -- --- PROOF ---
  -- presence first, then the shape, then the entries
  cases a with
  | none => cases b <;> simp [LinearSys.step_fieldFloat, LinearSys.IsFieldWithin]
  | some a =>
    cases b with
    | none => simp [LinearSys.step_fieldFloat, LinearSys.IsFieldWithin]
    | some b =>
      by_cases h : b.1 = a.1 ∧ b.2.1 = a.2.1
      · simp only [LinearSys.step_fieldFloat, dif_pos h, List.all_eq_true, List.mem_finRange,
          true_implies,
          LinearSys.aux_within tol_nonneg, LinearSys.IsFieldWithin,
          exists_prop_of_true h]
      · simp only [LinearSys.step_fieldFloat, dif_neg h, Bool.false_eq_true, false_iff]
        exact fun ⟨h', _⟩ => h h'


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.isequalFloat_iff {tol : ℝ} (tol_nonneg : 0 ≤ tol)
    (x y : List (Option (Σ r c : ℕ, Fin r → Fin c → ℝ))) : -- --- CONCL ---
    LinearSys.isequalFloat tol x y = true ↔
      List.Forall₂ (LinearSys.IsFieldWithin tol) x y := by -- --- PROOF ---
  -- as many fields, and every pair agrees
  unfold LinearSys.isequalFloat
  rw [List.forall₂_iff_zip, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine and_congr Iff.rfl ⟨fun h a b m => ?_, fun h p m => ?_⟩
  · exact (LinearSys.aux_field tol_nonneg a b).1 (h (a, b) m)
  · exact (LinearSys.aux_field tol_nonneg p.1 p.2).2 (h m)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
