module

public import CORALean.HybridDynamics.Definitions.StoredWellFormed
public import CORALean.HybridDynamics.Operations.StoredTransitionIsequalFloat
public import CORALean.HybridDynamics.Theorems.StoredFieldsIsequalFloatExact
public import CORALean.Global.LinProg.Certify.Theorems.EqualCertifiedExact

@[expose] public section

/-!
# Transitions found equal without a tolerance are the same

## Inputs
* `tol` – the tolerance
* `a` – the first transition
* `b` – the second transition

## Hypotheses
* `tol_nonpos` – the tolerance is not positive
* `ha` – the guard of `a` has an offset per row
* `hb` – the guard of `b` has an offset per row
* `h` – the answer is `true`

## Conclusion
* the same target, label, reset and guard, the guards as sets
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem StoredTransition.isequalFloat_exact {tol : 𝕋} {a b : StoredTransition 𝕋}
    (tol_nonpos : toReal tol ≤ 0) (ha : a.guard.IsWellFormed) (hb : b.guard.IsWellFormed)
    (h : a.isequalFloat tol b = true) :
    a.IsSame b := by
  simp only [isequalFloat, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, StoredFields.isequalFloat_exact tol_nonpos h.1.2,
    LinProg.equalCertified_exact tol_nonpos ha.1 ha.2 hb.1 hb.2 h.2⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
