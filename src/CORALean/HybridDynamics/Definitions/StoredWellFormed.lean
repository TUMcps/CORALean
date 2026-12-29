module

public import CORALean.HybridDynamics.Definitions.StoredAutomaton

@[expose] public section

/-!
# The regions of stored data have an offset per row

A region is read as `A x ≤ b`, `Ae x = be` only if every row has its offset; the oracle
refuses others.

## Inputs
* `H` – the region; for a transition or a location, the object

## Output
* the proposition that every region has an offset per row
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {𝕋 : Type}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- An offset per inequality and per equality. -/
def HalfspaceRows.IsWellFormed (H : HalfspaceRows 𝕋) : Prop :=
  H.b.size = H.A.size ∧ H.be.size = H.Ae.size

/-- The invariant and every guard. -/
def StoredLocation.IsWellFormed (a : StoredLocation 𝕋) : Prop :=
  a.invariant.IsWellFormed ∧ ∀ t ∈ a.transitions, t.guard.IsWellFormed

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
