module

public import CORALean.HybridDynamics.Operations.StepTimeFloat
public import CORALean.Global.Float.SoundFloatArithmetic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# `stepTimeFloat` brackets the time of the step

## Inputs
* `k` – number of the step
* `Δt` – step size

## Hypotheses
* `hΔ` – the step size is not negative

## Conclusion
* `k Δt` lies between the two values
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The bracket of a natural number holds it. -/
private theorem aux_natPair (k : ℕ) : -- --- CONCL ---
    toReal (step_natPair k : 𝕋 × 𝕋).1 ≤ k ∧
      (k : ℝ) ≤ toReal (step_natPair k : 𝕋 × 𝕋).2 := by -- --- PROOF ---
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [step_natPair, toReal_zero]
    | succ k =>
      obtain ⟨h1, h2⟩ := ih ((k + 1) / 2) (by omega)
      rw [step_natPair]
      set h : 𝕋 × 𝕋 := step_natPair ((k + 1) / 2)
      have d1 := addDown_le_add h.1 h.1
      have d2 := add_le_addUp h.2 h.2
      dsimp only
      -- twice the half, plus one for an odd number
      split_ifs with hk
      · have e : ((k + 1 : ℕ) : ℝ) = 2 * (((k + 1) / 2 : ℕ) : ℝ) := by
          have : k + 1 = 2 * ((k + 1) / 2) := by omega
          exact_mod_cast this
        rw [e]
        exact ⟨by dsimp only; linarith, by dsimp only; linarith⟩
      · have e : ((k + 1 : ℕ) : ℝ) = 2 * (((k + 1) / 2 : ℕ) : ℝ) + 1 := by
          have : k + 1 = 2 * ((k + 1) / 2) + 1 := by omega
          exact_mod_cast this
        have o1 := addDown_le_add (addDown h.1 h.1) one
        have o2 := add_le_addUp (addUp h.2 h.2) one
        rw [toReal_one] at o1 o2
        rw [e]
        exact ⟨by dsimp only; linarith, by dsimp only; linarith⟩


-- =======================================  MAIN THEOREM  ======================================= --

/-- `k Δt` lies between the two values of `stepTimeFloat`. -/
theorem stepTimeFloat_mem (k : ℕ) {Δt : 𝕋} (hΔ : 0 ≤ toReal Δt) :
    toReal (stepTimeFloat k Δt).1 ≤ k * toReal Δt ∧
      k * toReal Δt ≤ toReal (stepTimeFloat k Δt).2 := by
  obtain ⟨h1, h2⟩ := aux_natPair (𝕋 := 𝕋) k
  exact ⟨(mulDown_le_mul _ _).trans (mul_le_mul_of_nonneg_right h1 hΔ),
    (mul_le_mul_of_nonneg_right h2 hΔ).trans (mul_le_mulUp _ _)⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
