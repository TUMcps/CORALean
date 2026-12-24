module

public import CORALean.NN.Definitions.CrownBab
public import CORALean.NN.Definitions.ReluBab

@[expose] public section

/-!
# The options and the counts of a run of `relu-bab`

CORA.cpp's options of verify at `refinement_method` `"relu-bab"` that a verdict depends on beside
the guides, and its statistics `relu_bab_*`.

## Inputs
* `𝕋` – the dtype

## Output
* the types
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The options, Adam's for the steps of CROWN's bounds. -/
structure ReluBab.Options (𝕋 : Type) extends SetBasedNet.AdamOptions 𝕋 where
  /-- `relu_bab_crown_rounds`, one or none: CROWN's bounds of the layers' inputs at the root, with
  their steps and Adam's step on the slopes. -/
  bounds : Bool
  boundSteps : ℕ
  boundStep : 𝕋
  /-- `backward_bound`: CROWN's bound of the rows that the root's zonotope leaves open. -/
  backward : Bool
  /-- `verified_margin`, and `relu_bab_faces`, the unsplit neurons with faces at a node. -/
  margin : 𝕋
  faces : ℕ
  /-- `relu_bab_crown_windows`: each neuron's bounds on its receptive field. -/
  windows : Bool := false

/-- What a run says of a box: per ReLU layer the bounds of its inputs, recorded, cut by CROWN's and
of the zonotope's pass there; per search, in order, its polytope and its number of nodes. -/
structure ReluBab.Box (𝕋 : Type) where
  case : ℕ
  record : List (Array 𝕋 × Array 𝕋)
  layers : List (Array 𝕋 × Array 𝕋)
  enclosed : List (Array 𝕋 × Array 𝕋)
  searches : List (ℕ × ℕ)

/-- The polytopes left open by the roots, the nodes bounded and those of them closed, the searches'
roots included, the best row's bound of every node, a node before its children, and the boxes'
bounds. -/
structure ReluBab.Counts (𝕋 : Type) where
  opened : ℕ
  nodes : ℕ
  verified : ℕ
  bounds : List 𝕋
  /-- The searches of the box at hand, and the boxes, in the order of the run. -/
  searches : List (ℕ × ℕ)
  boxes : List (ReluBab.Box 𝕋)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
