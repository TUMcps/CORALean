module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifyZonoState
public import CORALean.ContDynamics.LinearSys.Operations.Basic
public import CORALean.ContDynamics.LinearSys.Operations.VerifyBoxOutFloat

@[expose] public section

/-!
# `LinearSys.standardReduceFloat`, the reduction between the steps of the standard reach

The generators of the varying input's solution after a step: all but the `count` of largest metric
(`LinearSys.verifyGirardFloat`, a stable order) join the box of the state.

## Inputs
* `count` – number of generators that stay
* `st` – state of the reach

## Output
* the state with the reduced generators
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The state with at most `count` generators of the varying input: the others, those of smallest
metric (stable), join the box. -/
def LinearSys.standardReduceFloat (count : ℕ) (st : LinearSys.VerifyZonoState 𝕋 n m) :
    LinearSys.VerifyZonoState 𝕋 n m :=
  let gir := st.P.map LinearSys.verifyGirardFloat
  let order := (List.range st.P.length).mergeSort fun i j => le (gir.getD i zero) (gir.getD j zero)
  let out := order.take (st.P.length - count)
  let red := LinearSys.verifyBoxOutFloat (st.P.zipIdx.map fun g => (g.1, !out.contains g.2)) st.b
  { st with P := red.1, b := red.2 }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
