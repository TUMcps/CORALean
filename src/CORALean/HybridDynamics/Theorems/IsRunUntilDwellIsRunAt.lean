module

public import CORALean.HybridDynamics.Operations.HybridAutomatonSystem
public import CORALean.HybridDynamics.Definitions.IsRunUntilDwell
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The runs of a hybrid automaton are those of its hybrid system

A run of at most `T` with `k` jumps has an exact length `t ≤ T`, and is a run of the hybrid system
of the automaton, if no transition leads into a final location. So the claims for the runs with
exact lengths hold for the runs of `HybridAutomaton.IsRunUntilDwell`.

## Inputs
* `HA` – hybrid automaton
* `final` – locations that end a run
* `dw` – whether the stays before a jump are positive
* `T` – bound of the length
* `k` – number of jumps
* `ℓ` – location at the start
* `ℓ'` – location at the end
* `x` – state at the start
* `y` – state at the end

## Hypotheses
* `hfin` – no transition leads into a final location
* `h` – the run

## Conclusion
* the hybrid system has the run, with a length of at most `T`
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open ContSetLike Scalar

variable {S G : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)] [∀ n, ContSetLike (G n) (Vec ℝ n)]
variable {L 𝕋 : Type} [Scalar 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- A run of at most `T` is a run of the hybrid system of some length `t ≤ T`. -/
theorem HybridAutomaton.IsRunUntilDwell.isRunAt {HA : HybridAutomaton S G L 𝕋 n} {final : L → Bool}
    (hfin : ∀ ℓ, ∀ e ∈ (HA.loc ℓ).trans, final e.target = false) {dw : Bool} {T : ℝ} {k : ℕ}
    {ℓ ℓ' : L} {x y : Vec ℝ n} (h : HA.IsRunUntilDwell dw T k ℓ x ℓ' y) : -- --- CONCL ---
    ∃ t ≤ T, (HA.system final).IsRunAt dw t ℓ x ℓ' y := by -- --- PROOF ---
  induction h with
  | flow h hτ => exact ⟨_, hτ, .stay ⟨_, _, h⟩ h.nonneg⟩
  | jump h hτ hdw hmem hguard rest ih =>
    obtain ⟨t, ht, hrun⟩ := ih
    exact ⟨_, by linarith, .jump ⟨_, _, h⟩ h.nonneg hdw
      ⟨_, hmem, hguard, rfl, hfin _ _ hmem, rfl⟩ hrun⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
