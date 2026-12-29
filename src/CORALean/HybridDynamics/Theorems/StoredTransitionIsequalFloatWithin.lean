module

public import CORALean.Global.LinProg.Certify.Theorems.EqualCertifiedWithin
public import CORALean.HybridDynamics.Definitions.StoredWellFormed
public import CORALean.HybridDynamics.Operations.StoredTransitionIsequalFloat
public import CORALean.HybridDynamics.Theorems.StoredFieldsIsequalFloatWithin

@[expose] public section

/-!
# Transitions found equal agree up to the tolerance

What `IsWithin` states, at any tolerance and whatever the solver returned. A tolerance that is not
positive counts as zero.

## Inputs
* `tol` – the tolerance
* `a` – the first transition
* `b` – the second transition

## Hypotheses
* `ha` – the guard of `a` has an offset per row
* `hb` – the guard of `b` has an offset per row
* `h` – the answer is `true`

## Conclusion
* the same target and label, the same reset and guard up to the tolerance
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem StoredTransition.isequalFloat_within {tol : 𝕋} {a b : StoredTransition 𝕋}
    (ha : a.guard.IsWellFormed) (hb : b.guard.IsWellFormed) (h : a.isequalFloat tol b = true) :
    a.IsWithin (max (toReal tol) 0) b := by
  simp only [isequalFloat, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, StoredFields.isequalFloat_within h.1.2,
    LinProg.equalCertified_within ha.1 ha.2 hb.1 hb.2 h.2⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
