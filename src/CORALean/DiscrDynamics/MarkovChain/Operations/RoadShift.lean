module

public import Mathlib.Data.List.FinRange
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A column of transitions moved along the road

`priv_roadTransitionCopying` of `build4road.m`: the states are the outside `0` and the cells, the
first dimension of which is the position. A column moved by `shift` positions sends what a state
held to the state `shift` further, and to the outside what passes the end.

## Inputs
* `add` – addition
* `zero` – zero
* `positions` – number of positions
* `shift` – how many positions the column moves
* `p` – the column

## Output
* the moved column
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {α : Type} {N : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The state that the probability of state `s` moves to. -/
@[step_of MarkovChain.shiftColumn]
def MarkovChain.step_roadTarget (positions shift s : ℕ) : ℕ :=
  if 0 < s ∧ (s - 1) % positions + shift < positions then s + shift else 0


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The column `p` moved by `shift` positions, the states added in their order. -/
def MarkovChain.shiftColumn (add : α → α → α) (zero : α) (positions shift : ℕ)
    (p : Fin N → α) : Fin N → α := fun t =>
  (List.finRange N).foldl (fun acc s =>
    if MarkovChain.step_roadTarget positions shift s.val = t.val then add acc (p s) else acc) zero

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
