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

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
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

/-- The polytopes left open by the roots, the nodes bounded and those of them closed, the searches'
roots included, and the best row's bound of every node, a node before its children. -/
structure ReluBab.Counts (𝕋 : Type) where
  opened : ℕ
  nodes : ℕ
  verified : ℕ
  bounds : List 𝕋

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
