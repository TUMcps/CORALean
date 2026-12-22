module

public import CORALean.HybridDynamics.Definitions.HybridSystem
public import CORALean.HybridDynamics.HybridAutomaton

@[expose] public section

/-!
# `HybridAutomaton.system`

The runs of a hybrid automaton that enter no final location: its stays, under inputs in `U` and
disturbances in `W` and inside the invariant throughout, and its jumps, where the guard holds, by
the reset. CORA's `params.finalLoc` ends a run where it enters such a location, so the states in it
are not part of the claim.

## Inputs
* `S` – sets of the inputs
* `G` – sets of the guards and invariants
* `L` – names of the locations
* `𝕋` – scalar type
* `n` – dimension
* `HA` – hybrid automaton
* `final` – locations that end a run

## Output
* the hybrid system
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open ContSetLike Scalar


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The hybrid system of the automaton, without the jumps into final locations. -/
def HybridAutomaton.system {S G : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)]
    [∀ n, ContSetLike (G n) (Vec ℝ n)] {L 𝕋 : Type} [Scalar 𝕋] {n : ℕ}
    (HA : HybridAutomaton S G L 𝕋 n) (final : L → Bool) : HybridSystem L n where
  IsStay ℓ τ x := ∃ u w, (HA.loc ℓ).IsTrajectory τ x u w
  IsJump ℓ x ℓ' y := ∃ e ∈ (HA.loc ℓ).trans, x ∈ toSet e.guard ∧ e.target = ℓ' ∧
    final ℓ' = false ∧ y = e.reset x

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
