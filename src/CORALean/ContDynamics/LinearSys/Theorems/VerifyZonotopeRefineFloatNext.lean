module

public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonotopeRefineFloat

@[expose] public section

/-!
# The search of the zonotope verification makes progress

Whatever the distances and the linear programs say, the next error bound is positive and at most
`LinearSys.verifyShrink < 1` times the last: the lower end `0.1 e` and the upper end `0.9 e` are
rounded down, and a bound that is not positive is refused.

## Inputs
* `specs` – float safe and unsafe sets in the output space
* `steps` – steps of the pass with their errors and output sets
* `asked` – per specification the stretches of cells open before the pass
* `left` – per specification the stretches of cells open after it
* `e` – float error bound of the pass
* `factors` – refinements by a factor before
* `D` – distances of the pass
* `e'` – next error bound

## Hypotheses
* `he` – the error bound of the pass is positive
* `h` – the search continues with `e'`

## Conclusion
* `e'` is positive and at most `LinearSys.verifyShrink` times `e`
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A bound that is returned is positive and within `0.9 e`. -/
private theorem LinearSys.aux_bound {e e' : 𝕋} (he : 0 < toReal e) (d : Option (𝕋 × 𝕋))
    (h : LinearSys.step_refineBound e d = .next e') : -- --- CONCL ---
    0 < toReal e' ∧ toReal e' ≤ (LinearSys.verifyShrink : ℝ) * toReal e := by -- --- PROOF ---
  -- `c e` rounded down, for a factor `c` rounded down that is at most `0.9`
  have hmul : ∀ c : ℚ, 0 ≤ c → c ≤ LinearSys.verifyShrink →
      toReal (mulDown (ratDown c) e) ≤ (LinearSys.verifyShrink : ℝ) * toReal e := by
    intro c hc hle
    have hle' : (c : ℝ) ≤ (LinearSys.verifyShrink : ℝ) := by exact_mod_cast hle
    exact (mulDown_le_mul _ _).trans
      (mul_le_mul_of_nonneg_right ((ratDown_le hc).trans hle') he.le)
  have htenth := hmul (3602879701896397 / 2 ^ 55) (by positivity)
    (by norm_num [LinearSys.verifyShrink])
  have hnine := hmul LinearSys.verifyShrink (by norm_num [LinearSys.verifyShrink]) le_rfl
  unfold LinearSys.step_refineBound at h
  dsimp only at h
  split_ifs at h with hpos
  simp only [LinearSys.VerifyChoice.next.injEq] at h
  subst h
  refine ⟨by simpa [toReal_zero] using toReal_lt_of_ltStrict hpos, ?_⟩
  rcases d with _ | ⟨d, ε⟩
  · exact htenth
  · simp only [toReal_maximum, toReal_minimum]
    exact max_le htenth ((min_le_right _ _).trans hnine)

/-- The same for the bound a choice names. -/
private theorem LinearSys.aux_choice {e e' : 𝕋} (he : 0 < toReal e)
    (D : LinearSys.VerifyDistances 𝕋) (errorOf : ℕ → 𝕋) (progress : Bool) (factors : ℕ)
    (h : LinearSys.step_refineChoice D errorOf progress e factors = .next e') : -- --- CONCL ---
    0 < toReal e' ∧ toReal e' ≤ (LinearSys.verifyShrink : ℝ) * toReal e := by -- --- PROOF ---
  unfold LinearSys.step_refineChoice at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · exact LinearSys.aux_bound he _ h
    · split at h
      · cases h
      · exact LinearSys.aux_bound he _ h


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.verifyZonotopeRefineFloat_next {specs : List (LinearSys.VerifySpecSet 𝕋 q)}
    {steps : List (LinearSys.AdaptiveSoundStep 𝕋 q)} {asked left : List (List (ℕ × ℕ))} {e : 𝕋}
    {factors : ℕ} {D : LinearSys.VerifyDistances 𝕋} {e' : 𝕋} (he : 0 < toReal e)
    (h : LinearSys.verifyZonotopeRefineFloat specs steps asked left e factors =
      .ok (D, .next e')) : -- --- CONCL ---
    0 < toReal e' ∧ toReal e' ≤ (LinearSys.verifyShrink : ℝ) * toReal e := by -- --- PROOF ---
  unfold LinearSys.verifyZonotopeRefineFloat at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · -- a violated safe set: a witness, no bound
      simp at h
    · split at h
      · cases h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact LinearSys.aux_choice he _ _ _ _ h.2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
