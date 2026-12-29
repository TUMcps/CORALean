module

public import CORALean.HybridDynamics.Definitions.StoredSame
public import CORALean.HybridDynamics.Operations.StoredFieldsIsequalFloat

@[expose] public section

/-!
# Matrices found equal without a tolerance are the same numbers

## Inputs
* `tol` – the tolerance
* `x` – the matrices of the first object
* `y` – the matrices of the second

## Hypotheses
* `tol_nonpos` – the tolerance is not positive
* `h` – the answer is `true`

## Conclusion
* the same shapes and the same real numbers
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem StoredFields.isequalFloat_exact {tol : 𝕋} {x y : StoredFields 𝕋}
    (tol_nonpos : toReal tol ≤ 0) (h : x.isequalFloat tol y = true) : -- --- CONCL ---
    x.IsSame y := by -- --- PROOF ---
  -- without a positive tolerance the numbers themselves are compared
  have htol : ltStrict zero tol = false := by
    by_contra hc
    have := toReal_lt_of_ltStrict (Bool.eq_true_of_not_eq_false hc)
    rw [toReal_zero] at this
    exact absurd tol_nonpos (not_le.mpr this)
  simp only [isequalFloat, htol, Bool.false_eq_true, if_false, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true] at h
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
      · simp only [step_sameField, step_same, dif_pos hd, List.all_eq_true, List.mem_finRange,
          true_implies, Bool.and_eq_true] at hs
        exact ⟨hd, fun i j => le_antisymm (toReal_le_of_le (hs i j).1)
          (toReal_le_of_le (hs i j).2)⟩
      · simp [step_sameField, dif_neg hd] at hs

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
