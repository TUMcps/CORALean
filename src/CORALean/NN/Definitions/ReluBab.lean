module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# The types of the branch and bound on a frozen zonotope (CORA.cpp's `relu-bab`)

What a search of one open polytope is given, and what it counts. A node of depth `d` puts the first
`d` neurons of one order on a side of zero; the next ones stay unsplit. A guide's numbers decide how
tight a node's bound is, never whether it holds: CORA.cpp takes the steps on the multipliers in
float32, and evaluates only the last ones again in float64.

## Inputs
* `𝕋` – the dtype

## Output
* the types
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- Where the numbers of a search come from. -/
structure ReluBab.Guide (𝕋 : Type) where
  /-- The neurons in the order of the splits, each its ReLU layer, its number there, both from 0,
  and the slope of its upper face. -/
  order : List (ℕ × ℕ × 𝕋)
  /-- Per node, given by the sides of its splits (`true`: at least zero), and per row and neuron of
  the order the multipliers of the neuron's three rows; `none`: the node is not bounded. -/
  node : List Bool → Option (ℕ → ℕ → 𝕋 × 𝕋 × 𝕋)

/-- How a search ends: whether every node is closed, the nodes bounded and those of them closed, the
root one of them, and the best row's bound of each, a node before its children. -/
structure ReluBab.Run (𝕋 : Type) where
  closed : Bool
  nodes : ℕ
  verified : ℕ
  bounds : List 𝕋

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
