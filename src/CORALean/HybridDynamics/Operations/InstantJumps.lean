module

public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-!
# The instant jumps of a hybrid automaton at one time (CORA.cpp's livelock check)

A location with an instant transition is left at once. CORA.cpp's queue of `reach` follows these
jumps and stops at a location without an instant transition, or with a livelock at the first
location that it has already left at this time (`priv_reach_queue`, CORA's
`parallelHybridAutomaton/private/priv_checkLivelock`).

## Inputs
* `target` – the target of the instant transition of each location, `none` without one

The further arguments are the state of the recursion: a bound on the jumps, the locations left so
far at this time and the location entered.

## Output
* the locations entered, in order, and whether the last one had been left before
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The locations entered by the instant jumps from `ℓ` after those of `chain`, and whether they
end in a livelock. -/
def HybridAutomaton.instantJumps (target : ℕ → Option ℕ) : ℕ → List ℕ → ℕ → List ℕ × Bool
  | 0, chain, ℓ => (chain ++ [ℓ], false)
  | fuel + 1, chain, ℓ =>
    match target ℓ with
    | none => (chain ++ [ℓ], false)
    | some next =>
      if ℓ ∈ chain then (chain ++ [ℓ], true)
      else HybridAutomaton.instantJumps target fuel (chain ++ [ℓ]) next

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
