module

public import CORALean.Global.Float.FloatOps
public import CORALean.HybridDynamics.Parallel.Definitions.ComponentCora
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# `ParallelHybridAutomaton.outputsCora`

CORA.cpp's `priv_outputs`: the output matrix `C` of every component on the joint state, its
column `j` at the column `stateBind j` and every other column `0`. The input slots bound to an
output read it as `C x` of the joint state.

## Inputs
* `comps` – the components in their locations

## Output
* the output matrix of each component on the joint state
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {N : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def ParallelHybridAutomaton.outputsCora (comps : List (ParallelHybridAutomaton.ComponentCora 𝕋 N)) :
    List (Σ p, Mat 𝕋 p N) :=
  comps.map fun (comp : ParallelHybridAutomaton.ComponentCora 𝕋 N) =>
    -- the state of the component at each joint coordinate, if any
    let src : Fin N → Option (Fin comp.n) :=
      fun s => (List.finRange comp.n).find? fun j => comp.stateBind j = s
    ⟨comp.p, fun l s => match src s with
      | some j => comp.C l j
      | none => zero⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
