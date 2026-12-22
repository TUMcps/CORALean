module

public import CORALean.Global.LinProg.Certify.Operations.CertifyExact

@[expose] public section

/-!
# A rounded bound of `LinProg.certifyExact` is checked, not trusted

The scalar a certificate keeps for a rational `q` is no NaN, is not the infinity of the other side,
and its exact value lies on the claimed side of `q`. Each is tested on the value itself, and the
proof uses no law of the scalar's arithmetic: it holds as well where every operation rounds to
nearest. The infinity of the claimed side is kept, a true bound that says nothing.

## Inputs
* `q` – the exact value

## Hypotheses
* none

## Conclusion
* a kept lower bound is at most `q`, a kept upper bound at least `q`, neither a NaN nor the
  opposite infinity
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- =======================================  MAIN THEOREM  ======================================= --

theorem certifyExact_rounded (q : ℚ) : -- --- CONCL ---
    (∀ v : 𝕋, step_roundDownChecked q = some v → ToRat.isNaN v = false ∧
      (ltStrict (zero : 𝕋) (divUp one zero) = true → le (divUp one zero) v = false) ∧
      ToRat.toRat v ≤ q) ∧
    ∀ v : 𝕋, step_roundUpChecked q = some v → ToRat.isNaN v = false ∧
      (ltStrict (zero : 𝕋) (divUp one zero) = true → le v (neg (divUp one zero)) = false) ∧
      q ≤ ToRat.toRat v := by -- --- PROOF ---
  -- a kept candidate passed both tests
  refine ⟨fun v h => ?_, fun v h => ?_⟩
  · unfold step_roundDownChecked at h
    have hv := List.find?_some h
    simp only [step_isCandidate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      Bool.and_eq_false_imp, if_true] at hv
    exact ⟨hv.1.1, hv.1.2, hv.2⟩
  · unfold step_roundUpChecked at h
    have hv := List.find?_some h
    simp only [step_isCandidate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      Bool.and_eq_false_imp, Bool.false_eq_true, if_false] at hv
    exact ⟨hv.1.1, hv.1.2, hv.2⟩

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
