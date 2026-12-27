module

public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonotopeRefineFloatNext

@[expose] public section

/-!
# The error bounds of the search fall geometrically

Along a search every error bound is the next one of the last
(`LinearSys.verifyZonotopeRefineFloat_next`), so after `k` refinements it is at most
`LinearSys.verifyShrink ^ k` times the first, and the search does not stall at a bound.

## Inputs
* `specs` – float safe and unsafe sets in the output space
* `E` – error bounds of the passes
* `k` – number of refinements

## Hypotheses
* `h0` – the first error bound is positive
* `h` – every refinement up to `k` leads from one error bound to the next

## Conclusion
* the bound after `k` refinements is positive and at most `verifyShrink ^ k` times the first
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.verifyZonotopeRefineFloat_progress (specs : List (LinearSys.VerifySpecSet 𝕋 q))
    (E : ℕ → 𝕋) (k : ℕ) (h0 : 0 < toReal (E 0))
    (h : ∀ i < k, ∃ steps asked left factors D,
      LinearSys.verifyZonotopeRefineFloat specs steps asked left (E i) factors =
        .ok (D, .next (E (i + 1)))) : -- --- CONCL ---
    0 < toReal (E k) ∧
      toReal (E k) ≤ (LinearSys.verifyShrink : ℝ) ^ k * toReal (E 0) := by -- --- PROOF ---
  induction k with
  | zero => exact ⟨h0, by simp⟩
  | succ k ih =>
    obtain ⟨hpos, hle⟩ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨steps, asked, left, factors, D, hk⟩ := h k (Nat.lt_succ_self k)
    obtain ⟨hpos', hle'⟩ := LinearSys.verifyZonotopeRefineFloat_next hpos hk
    refine ⟨hpos', hle'.trans ?_⟩
    have hs : (0 : ℝ) ≤ (LinearSys.verifyShrink : ℝ) := by norm_num [LinearSys.verifyShrink]
    calc (LinearSys.verifyShrink : ℝ) * toReal (E k)
        ≤ LinearSys.verifyShrink * (LinearSys.verifyShrink ^ k * toReal (E 0)) :=
          mul_le_mul_of_nonneg_left hle hs
      _ = _ := by rw [pow_succ]; ring

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
