module

public import CORALean.ContDynamics.NonlinearSys.Definitions.IsFlow
public import CORALean.HybridDynamics.Definitions.ExprAutomaton
public import CORALean.HybridDynamics.Definitions.HybridSystem
public import CORALean.HybridDynamics.HybridAutomaton
public import CORALean.HybridDynamics.Operations.ExprLocationSystem

@[expose] public section

/-!
# `ExprAutomaton.system`

The runs of a hybrid automaton with nonlinear flows that enter no final location: its stays, flows
of the location's system under inputs in `U` and inside the invariant throughout, and its jumps,
where the guard holds, by the reset. CORA's `params.finalLoc` ends a run where it enters such a
location, so the states in it are not part of the claim.

## Inputs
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

open CORALean.Float ContSetLike

variable {L 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The hybrid system of the automaton, without the jumps into final locations. -/
def ExprAutomaton.system (HA : ExprAutomaton L 𝕋 n) (final : L → Bool) : HybridSystem L n where
  IsStay ℓ τ x := (HA.loc ℓ).sys.IsFlow (HA.loc ℓ).U.toSet τ x ∧
    ∀ t ∈ Set.Icc 0 τ, x t ∈ (HA.loc ℓ).inv.toSet
  IsJump ℓ x ℓ' y := ∃ e ∈ (HA.loc ℓ).trans, x ∈ e.guard.toSet ∧ e.target = ℓ' ∧
    final ℓ' = false ∧ y = e.reset x

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
