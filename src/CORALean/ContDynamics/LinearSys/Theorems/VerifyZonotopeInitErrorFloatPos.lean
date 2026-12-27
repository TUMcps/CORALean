module

public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonotopeInitErrorFloat

@[expose] public section

/-!
# The first error bound is positive

The simulation and the exponential behind it are suggestions, so nothing is claimed of how near the
bound is to the distance of the reachable outputs to the specifications. What the search needs is a
positive bound, which every refinement then shrinks (`LinearSys.verifyZonotopeRefineFloat_next`).

## Inputs
* `A` – float system matrix
* `C` – float output matrix
* `c` – float center of the initial set
* `G` – float generators of the initial set
* `specs` – float safe and unsafe sets in the output space
* `tFinal` – horizon

## Hypotheses
* none

## Conclusion
* the first error bound, if there is one, is positive
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m q : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.verifyZonotopeInitErrorFloat_pos {A : Mat 𝕋 n n} {C : Mat 𝕋 q n} {c : Vec 𝕋 n}
    {G : Mat 𝕋 n m} {specs : List (LinearSys.VerifySpecSet 𝕋 q)} {tFinal : 𝕋} : -- --- CONCL ---
    ∀ ε ∈ LinearSys.verifyZonotopeInitErrorFloat A C c G specs tFinal,
      0 < toReal ε := by -- --- PROOF ---
  intro ε h
  replace h : LinearSys.verifyZonotopeInitErrorFloat A C c G specs tFinal = some ε := h
  unfold LinearSys.verifyZonotopeInitErrorFloat at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨r, -, h⟩ := h
  split_ifs at h with hpos
  simp only [Option.some.injEq] at h
  subst h
  simpa [toReal_zero] using toReal_lt_of_ltStrict (Bool.and_eq_true_iff.mp hpos).1

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
