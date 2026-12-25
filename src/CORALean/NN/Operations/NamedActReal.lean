module

public import CORALean.NN.Definitions.NamedNetFloat

@[expose] public section

/-!
# A named activation of a layer over the reals

The function of its name on every neuron, or the product of the halves.

## Inputs
* `m` – number of neurons
* `a` – the activation

## Output
* the activation of the real network
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The activation over the reals. -/
noncomputable def NamedAct.real {m : ℕ} (a : NamedAct m) : Real.GraphAct m :=
  match a with
  | .elementwise f => .elementwise fun i => (f i).fn
  | .product n => .product n
  | .guarded f => .elementwise fun i => (f i).fn

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
