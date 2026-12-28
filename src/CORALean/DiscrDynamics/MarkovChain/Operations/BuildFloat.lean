module

public import CORALean.DiscrDynamics.MarkovChain.Operations.Basic
public import CORALean.DiscrDynamics.GridPartition.Operations.IntersectingCellsFloat

@[expose] public section

/-!
# The column that `build` writes, generic in the scalar

`MarkovChain::build` of CORA.cpp (CORA's `@markovchain/build`): the share of the points in every
state, the state of a point being the first cell that meets it (`0` the outside). At `ℝ` it is
`MarkovChain.transitionProbability` (`sharesFloat_eq`).

## Inputs
* `field` – grid partition
* `tol` – cell tolerance
* `pts` – points

## Output
* the states that have a point, with their shares
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def MarkovChain.sharesFloat (field : Float.GridPartition 𝕋 n) (tol : 𝕋) (pts : List (Fin n → 𝕋)) :
    List (Fin (Float.GridPartition.nrOfCells field + 1) × 𝕋) :=
  -- the first cell of every point
  let states := pts.map fun x => (Float.GridPartition.intersectingCells field tol x x).headD 0
  let count := fun k : ℕ => (List.range k).foldl (fun a _ => addUp a one) (zero : 𝕋)
  -- the share of every state that has a point
  (List.finRange (Float.GridPartition.nrOfCells field + 1)).filterMap fun s =>
    let c := (states.filter (· = s.val)).length
    if c = 0 then none else some (s, divUp (count c) (count pts.length))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
