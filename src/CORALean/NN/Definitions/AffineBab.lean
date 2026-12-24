module

public import CORALean.NN.Definitions.Bracket

@[expose] public section

/-!
# The branch and bound on a chain's affine forms: its data

CORA.cpp's `affine-bab` (`AffineTable`, `Problem`, `AffineBabOptions`). With one slope per ReLU
that crosses zero, below and above, every neuron's input and every output row is affine in factors
in `[-1, 1]`: one per input, one per crossing neuron.
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic


-- ========================================  MAIN TYPE  ========================================= --

/-- A row on a layer's inputs in a backward pass: its coefficients, the constant, and for each
crossing neuron after it the coefficient there and half the offset of the neuron's lines. -/
structure AffineRow (𝕋 : Type) (n : ℕ) where
  row : Vector (Bracket 𝕋) n
  const : Bracket 𝕋
  errs : List (Bracket 𝕋 × 𝕋)

/-- An affine form in `N` factors. -/
structure AffineForm (𝕋 : Type) (N : ℕ) where
  coef : Vector (Bracket 𝕋) N
  center : Bracket 𝕋

/-- At factors `e` the form is `v`, for coefficients and a center within its brackets. -/
def AffineForm.Holds {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {N : ℕ} (f : AffineForm 𝕋 N)
    (e : ℕ → ℝ) (v : ℝ) : Prop :=
  ∃ (A : Fin N → ℝ) (c : ℝ), (∀ g, (f.coef.get g).Holds (A g)) ∧ f.center.Holds c ∧
    v = c + ∑ g, A g * e g.1

/-- A crossing neuron: the form of its input, that input's bounds, and its lines. -/
structure AffineNeuron (𝕋 : Type) (N : ℕ) extends AffineForm 𝕋 N where
  l : 𝕋
  u : 𝕋
  slope : 𝕋
  half : 𝕋

/-- A neuron as a split of a row: the place of its own factor, and per side (inactive, active) the
row's coefficient of the neuron's form and the shift of its constant once the factor is replaced. -/
structure AffineSplit (𝕋 : Type) (N : ℕ) extends AffineNeuron 𝕋 N where
  own : ℕ
  ratio : Bool → Bracket 𝕋
  shift : Bool → Bracket 𝕋

/-- A split of a node: its neuron, whether it is inactive (`z ≤ 0`) or active (`z ≥ 0`), and the
multipliers of the side and of the neuron's bound on it. -/
structure AffineSide (𝕋 : Type) (N : ℕ) where
  split : AffineSplit 𝕋 N
  off : Bool
  p : 𝕋
  q : 𝕋

/-- What a node is compared by: whether a side of it is empty, and its bounds, one by the steps and
two at a guide's numbers (at the multipliers and at none); none where it is not evaluated. -/
structure AffineValue (𝕋 : Type) where
  empty : Bool
  values : List 𝕋

/-- The options (CORA.cpp's `affine_bab_*`). -/
structure AffineOptions (𝕋 : Type) where
  /-- Whether the lines take the chords' slopes, else the best of the row's root. -/
  chord : Bool
  /-- Polyak's steps on a node's multipliers, toward the value `target`. -/
  polyak : ℕ
  target : 𝕋
  /-- The bisections of the line search that orders the splits. -/
  bisections : ℕ
  /-- What the bound is lowered by, in units of the terms' sizes: the format's machine epsilon. -/
  eps : 𝕋
  /-- A side that no factor reaches by more than this is empty. -/
  emptySide : 𝕋
  /-- The least divisor, a norm's or a breakpoint's. -/
  tiny : 𝕋
  /-- The nodes bounded at once, the open nodes' bytes and the batches at most. -/
  batch : ℕ
  frontierBytes : ℕ
  batches : ℕ

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
