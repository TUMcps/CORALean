module

public import CORALean.Global.Float.FloatOps
public import CORALean.NN.Definitions.AffineBab
public import CORALean.NN.Definitions.SetBasedNetAdamOptions
public import Mathlib.Data.Sign.Defs

@[expose] public section

/-!
# The nodes and the options of the branch and bound with CROWN's bound

CORA.cpp's `crown-bab` (`priv_crown_bab.cpp`): a node is a sign
per ReLU neuron, and per row of the property the slopes and multipliers of the row's best bound.
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The options of the branch and bound with CROWN's bound (CORA.cpp's `crown_bab_*`). -/
structure CrownBab.Options (𝕋 : Type) extends SetBasedNet.AdamOptions 𝕋 where
  /-- The steps on a node's slopes and multipliers, and on the root's. -/
  steps : ℕ
  rootSteps : ℕ
  /-- Adam's step on the slopes in `[0, 1]`, and on the multipliers at least `0`. -/
  alphaStep : 𝕋
  betaStep : 𝕋
  /-- `verified_margin`: a row verifies a node when its bound exceeds it. -/
  margin : 𝕋
  /-- The nodes bounded at once, two per parent. -/
  batch : ℕ
  /-- The weakest open nodes whose corners are checked as counterexamples. -/
  witnesses : ℕ
  /-- The open nodes, and the batches, at most (else unknown). -/
  frontier : ℕ
  batches : ℕ

/-- The options of CORA.cpp's verify at `refinement_method` `"crown-bab"`. -/
structure CrownBab.VerifyOptions (𝕋 : Type) extends CrownBab.Options 𝕋 where
  /-- `relu_bab_crown_rounds`, one or none: CROWN's bounds of the layers' inputs at the root, with
  their steps and Adam's step on the slopes. -/
  bounds : Bool
  boundSteps : ℕ
  boundStep : 𝕋
  /-- The candidates confirmed per check. -/
  maxCandidates : ℕ
  /-- `affine_bab`: the options of the search on the affine forms, run first on the polytopes of one
  row, or none. -/
  affine : Option (AffineOptions 𝕋)
  /-- `relu_bab_crown_windows`: each neuron's bounds on its receptive field. -/
  windows : Bool := false

/-- The bounds of the search of one open polytope, in the order of the run. -/
structure CrownBab.Search (𝕋 : Type) where
  /-- The polytope. -/
  polytope : ℕ
  /-- The search on the affine forms, if it ran: the row's bound on the whole box and what its nodes
  were compared by. -/
  affine : Option (𝕋 × List (AffineValue 𝕋))
  /-- The search with CROWN's bound, if it ran: the rows' bounds at its root and per node, in the
  order in which the nodes are bounded, the rows' best bounds with those of the nodes above it. -/
  crown : Option (List 𝕋 × List (List 𝕋))

/-- The bounds of one box, in the order of the run. -/
structure CrownBab.Box (𝕋 : Type) where
  /-- The box. -/
  case : ℕ
  /-- The bounds of the ReLUs' inputs, per ReLU layer the lower and the upper ones: of the recorded
  chain, and those at which the run goes on, after CROWN's bounds cut them. -/
  record : List (Array 𝕋 × Array 𝕋)
  layers : List (Array 𝕋 × Array 𝕋)
  /-- The bounds that the zonotope's second pass takes its lines at, its own cut by `layers`;
  computed where they are read. -/
  enclosed : Unit → List (Array 𝕋 × Array 𝕋)
  /-- The polytopes whose rows are bounded at the root together, and these rows' bounds, polytope by
  polytope; none where only one is open. -/
  roots : Option (List ℕ × List 𝕋)
  /-- The searches of the open polytopes. -/
  searches : List (CrownBab.Search 𝕋)

/-- What a run counts: the polytopes left open by the root's zonotope, the nodes bounded and those
of them verified, the least root margin of a search, and the bounds it took. -/
structure CrownBab.Counts (𝕋 : Type) where
  opened : ℕ
  nodes : ℕ
  verified : ℕ
  root : Option 𝕋
  /-- The polytopes that the search on the affine forms verified, and its nodes. -/
  affineVerified : ℕ
  affineNodes : ℕ
  /-- The searches of the box at hand, and the boxes. -/
  searches : List (CrownBab.Search 𝕋)
  boxes : List (CrownBab.Box 𝕋)

/-- What a node knows of one row of the property. -/
structure CrownBab.Row (𝕋 : Type) (n : ℕ) where
  /-- The best bound of the passes, with its slopes and multipliers per ReLU layer. -/
  best : 𝕋
  α : List (Array 𝕋)
  β : List (Array 𝕋)
  /-- The corner of the box where the last pass attains its bound, and what `CrownNet.sweep` gives
  per layer there. -/
  corner : Vector 𝕋 n
  layers : List (Array 𝕋 × Array 𝕋 × Array 𝕋)
  /-- The ascent: slopes and multipliers with Adam's means. -/
  αs : List (Array 𝕋 × Array 𝕋 × Array 𝕋)
  βs : List (Array 𝕋 × Array 𝕋 × Array 𝕋)

/-- A node: its splits, `1` inactive (`z ≤ 0`), `-1` active (`z ≥ 0`), `0` not split. -/
structure CrownBab.Node (𝕋 : Type) (n K : ℕ) where
  signs : List (Array SignType)
  /-- The rows' best bounds of the node and the nodes above it. -/
  best : Vector 𝕋 K
  rows : Vector (CrownBab.Row 𝕋 n) K
  /-- The layer and the neuron to split next, `none` where every one is. -/
  next : Option (ℕ × ℕ)

/-- How a search ends: every node verified, a point that the check confirmed, or neither. -/
inductive CrownBab.Verdict (α : Type) where
  | verified
  | falsified (point : α)
  | unknown

/-- The search's verdict, its root's bounds, the nodes bounded and those of them verified, and the
least best bound among the last open nodes. -/
structure CrownBab.Result (𝕋 α : Type) (K : ℕ) where
  verdict : CrownBab.Verdict α
  root : Vector 𝕋 K
  nodes : ℕ
  verified : ℕ
  openMargin : Option 𝕋
  /-- Per node below the root, in the order in which they are bounded, its rows' best bounds. -/
  bounds : List (List 𝕋)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
