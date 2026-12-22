module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# What guides a branch and bound over ReLU splits

CORA.cpp takes the steps on a node's slopes and multipliers in float32 (`crown_bab_search`,
`affine_bab_search`) and then evaluates the node once in float64 at the numbers they end at: only
that bound decides. A guide is where these numbers come from. It is a function of any kind, since
the evaluation clamps the slopes to `[0, 1]` and the multipliers to `[0, ∞)`, and a bound holds at
all of these. The neurons split next are free too: a node's two children cover it at any neuron.

## Inputs
* `𝕋` – the dtype

## Output
* the type of the guides of a run
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The slopes and the multipliers per ReLU layer of a node's row: node `0` is the root, node
`m + 1` the `m`-th node bounded below it. -/
abbrev CrownBab.Guide (𝕋 : Type) : Type := ℕ → ℕ → List (Array 𝕋) × List (Array 𝕋)

/-- For the `m`-th node on the affine forms whether it is evaluated (else it stays open), and per
split the multipliers of its side and of its neuron's bound. -/
abbrev AffineGuide (𝕋 : Type) : Type := ℕ → Bool × Array (𝕋 × 𝕋)

/-- The neuron that node `m` splits next, its ReLU layer and its number there (`none`: no neuron is
left), numbered as in `Guide`: CORA.cpp's look-ahead (`crown_bab_fsb`), or any choice. -/
abbrev CrownBab.Branching : Type := ℕ → Option (ℕ × ℕ)

/-- The guides of a run, `none` where the steps are the run's own: per box those of all open rows'
roots, and per box and polytope those of the two searches and the neurons split next. -/
structure CrownBab.Guides (𝕋 : Type) where
  roots : ℕ → Option (CrownBab.Guide 𝕋) := fun _ => none
  search : ℕ → ℕ → Option (CrownBab.Guide 𝕋) := fun _ _ => none
  affine : ℕ → ℕ → Option (AffineGuide 𝕋) := fun _ _ => none
  branching : ℕ → ℕ → Option CrownBab.Branching := fun _ _ => none

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
