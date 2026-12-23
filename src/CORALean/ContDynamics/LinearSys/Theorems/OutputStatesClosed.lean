module

public import CORALean.ContDynamics.LinearSys.Operations.OutputStates
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# `LinearSys.outputStates` is closed under the dynamics

The listed states occur once; a state outside of the list is in no row of the outputs and in no
derivative of a listed state.

## Inputs
* `A` – float system matrix
* `Cs` – float rows of the halfspaces in the output
* `Cm` – float output matrix

## Hypotheses
* none

## Conclusion
* the entries of `A` from a listed row to another state and those of every product `C_s C` are zero
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n p r : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry that is certainly zero is zero. -/
private lemma aux_isZero {x : 𝕋} (h : LinearSys.step_entryIsZero x = true) : toReal x = 0 := by
  rw [LinearSys.step_entryIsZero, Bool.and_eq_true] at h
  exact le_antisymm (toReal_zero (𝕋 := 𝕋) ▸ toReal_le_of_le h.1)
    (toReal_zero (𝕋 := 𝕋) ▸ toReal_le_of_le h.2)


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.outputStates_closed (A : Mat 𝕋 n n) (Cs : Mat 𝕋 r p) (Cm : Mat 𝕋 p n)
    : -- --- CONCL ---
    (LinearSys.outputStates A Cs Cm).Nodup ∧
      (∀ k ∈ LinearSys.outputStates A Cs Cm, ∀ i ∉ LinearSys.outputStates A Cs Cm,
        toReal (A k i) = 0) ∧
      ∀ i ∉ LinearSys.outputStates A Cs Cm, ∀ q j,
        toReal (Cs q j) * toReal (Cm j i) = 0 := by -- --- PROOF ---
  simp only [LinearSys.outputStates]
  split_ifs with h
  swap
  · exact ⟨List.nodup_finRange n, fun k _ i hi => absurd (List.mem_finRange i) hi,
      fun i hi => absurd (List.mem_finRange i) hi⟩
  -- the set does not grow, and holds what the rows read
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨hclosed, hread⟩ := h
  refine ⟨(List.nodup_finRange n).filter _, fun k hk i hi => ?_, fun i hi q j => ?_⟩
  · -- a state that a listed derivative reads would be listed
    have hk' := (List.mem_filter.mp hk).2
    have hi' := (List.mem_filter.not.mp hi)
    simp only [List.mem_finRange, true_and, Bool.not_eq_true] at hi'
    have hc := hclosed i (List.mem_finRange i)
    rw [beq_iff_eq, hi'] at hc
    simp only [LinearSys.step_outputRound, Fin.getElem_fin, Vector.getElem_ofFn,
      Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true, Bool.not_eq_true', not_and,
      Bool.not_eq_false] at hc
    exact aux_isZero (hc.2 k (List.mem_finRange k) hk')
  · -- nor is a state outside read by a row
    have hi' := (List.mem_filter.not.mp hi)
    simp only [List.mem_finRange, true_and, Bool.not_eq_true] at hi'
    have hr := hread i (List.mem_finRange i)
    rw [hi', Bool.or_false, Bool.not_eq_true'] at hr
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, List.any_eq_false] at hr
    by_cases hz : LinearSys.step_entryIsZero (Cs q j) = true
    · rw [aux_isZero hz, zero_mul]
    · have := hr q (List.mem_finRange q)
      rw [List.any_eq_true] at this
      push Not at this
      have := this j (List.mem_finRange j)
      simp only [Bool.not_eq_true] at hz
      simp only [hz, Bool.not_false, Bool.true_and, Bool.not_eq_true', ne_eq, Bool.not_eq_false]
        at this
      rw [aux_isZero this, mul_zero]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
