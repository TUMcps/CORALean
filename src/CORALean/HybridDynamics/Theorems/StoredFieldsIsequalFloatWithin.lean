module

public import CORALean.HybridDynamics.Definitions.StoredWithin
public import CORALean.HybridDynamics.Operations.StoredFieldsIsequalFloat

@[expose] public section

/-!
# Matrices found equal agree up to the tolerance

Every difference is computed from above, so the numbers themselves agree up to the tolerance. A
tolerance that is not positive counts as zero.

## Inputs
* `tol` – the tolerance
* `x` – the first fields
* `y` – the second fields

## Hypotheses
* `h` – the answer is `true`

## Conclusion
* the same shapes, and numbers that agree up to the tolerance
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Two numbers that pass the test agree up to the tolerance. -/
private theorem StoredFields.aux_within {tol a b : 𝕋} (ht : 0 ≤ toReal tol)
    (h : step_within tol a b = true) : -- --- CONCL ---
    |toReal a - toReal b| ≤ toReal tol ∨
      |toReal a - toReal b| ≤ toReal tol * min |toReal a| |toReal b| := by -- --- PROOF ---
  -- the computed difference is one from above
  have hd : |toReal a - toReal b| ≤
      toReal (maximum (addUp a (neg b)) (addUp b (neg a)) : 𝕋) := by
    have h1 := add_le_addUp a (neg b)
    have h2 := add_le_addUp b (neg a)
    rw [toReal_neg] at h1 h2
    rw [toReal_maximum, abs_le']
    exact ⟨le_max_of_le_left (by linarith), le_max_of_le_right (by linarith)⟩
  simp only [step_within, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | ⟨hm, h⟩) | ⟨h1, h2⟩
  · exact Or.inl (hd.trans (toReal_le_of_le h))
  -- relative to the smaller magnitude
  · have hm := toReal_lt_of_ltStrict hm
    rw [toReal_zero] at hm
    have hq := (div_le_divUp _ _ hm).trans (toReal_le_of_le h)
    rw [div_le_iff₀ hm] at hq
    simp only [toReal_minimum, toReal_maximum, toReal_neg] at hq
    exact Or.inr (hd.trans (by simpa only [toReal_maximum, abs_eq_max_neg] using hq))
  · rw [le_antisymm (toReal_le_of_le h1) (toReal_le_of_le h2), sub_self, abs_zero]
    exact Or.inl ht

/-- What the chosen test says at a tolerance that is not positive counted as zero. -/
private theorem StoredFields.aux_agree {tol a b : 𝕋}
    (h : (if ltStrict zero tol then step_within tol else step_same) a b = true) : -- --- CONCL ---
    |toReal a - toReal b| ≤ max (toReal tol) 0 ∨
      |toReal a - toReal b| ≤ max (toReal tol) 0 * min |toReal a| |toReal b| := by -- --- PROOF ---
  split at h
  · rename_i ht
    have ht := toReal_lt_of_ltStrict ht
    rw [toReal_zero] at ht
    rw [max_eq_left ht.le]
    exact aux_within ht.le h
  -- the same numbers
  · simp only [step_same, Bool.and_eq_true] at h
    rw [le_antisymm (toReal_le_of_le h.1) (toReal_le_of_le h.2), sub_self, abs_zero]
    exact Or.inl (le_max_right _ _)


-- =======================================  MAIN THEOREM  ======================================= --

theorem StoredFields.isequalFloat_within {tol : 𝕋} {x y : StoredFields 𝕋}
    (h : x.isequalFloat tol y = true) : -- --- CONCL ---
    x.IsWithin (max (toReal tol) 0) y := by -- --- PROOF ---
  simp only [isequalFloat, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine List.forall₂_iff_zip.mpr ⟨h.1, fun {a b} hab => ?_⟩
  have hs := h.2 (a, b) hab
  -- absent on one side only, or of another shape, is not equal
  cases a with
  | none => cases b with
    | none => trivial
    | some b => simp [step_sameField] at hs
  | some a => cases b with
    | none => simp [step_sameField] at hs
    | some b =>
      by_cases hd : b.1 = a.1 ∧ b.2.1 = a.2.1
      · simp only [step_sameField, dif_pos hd, List.all_eq_true, List.mem_finRange,
          true_implies] at hs
        exact ⟨hd, fun i j => aux_agree (hs i j)⟩
      · simp [step_sameField, dif_neg hd] at hs

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
