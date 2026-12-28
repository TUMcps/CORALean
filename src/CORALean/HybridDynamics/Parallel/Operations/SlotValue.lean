module

public import CORALean.Global.Float.Instances.Real.Instances
public import CORALean.HybridDynamics.Parallel.Definitions.ComponentCora

@[expose] public section

/-!
# The value of an input slot at a point of the product

CORA binds every input of a component to a global input or to an output of a component
(`compInputBinds`). Over the reals that slot then has the value of the global input, or of the
output
`C x` at the joint state `x`. A slot that names no global input, no component or no output row has
the value `0`, as CORA.cpp's merge of the flows adds nothing for it.

## Inputs
* `C` – output matrices of the components on the joint state
* `x` – joint state
* `u` – global inputs

## Output
* the value of a slot, given as its binding (none for an input without one)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {N g : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The value of an input slot at the joint state `x` and the global inputs `u`. -/
def ParallelHybridAutomaton.slotValue (C : List (Σ p, Mat ℝ p N)) (x : Fin N → ℝ)
    (u : Fin g → ℝ) : Option (Option ℕ × ℕ) → ℝ
  | some (none, a) => if h : a < g then u ⟨a, h⟩ else 0
  | some (some c, l) => match C[c]? with
    | some ⟨p, Cc⟩ => if h : l < p then ∑ s, Cc ⟨l, h⟩ s * x s else 0
    | none => 0
  | none => 0

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
