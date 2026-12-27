module

public import CORALean.NN.Definitions.Bracket
public import CORALean.NN.Layers.Definitions.LineJacobian
public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.NN.Definitions.ActivationKind
public import CORALean.NN.Layers.Definitions.Relu
public import CORALean.NN.Layers.Definitions.Sigmoid
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

/-!
# `NN/Definitions`: small declarations

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --


namespace CORALean


-- ===================================  `ActivationKind.fn`  ==================================== --
-- Authors:       Claude Opus 5.5
-- Written:       03-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The scalar function: `max t 0`, the logistic function, or `tanh`. -/
noncomputable def ActivationKind.fn : ActivationKind → ℝ → ℝ
  | .relu => Real.relu
  | .sigmoid => Real.sigmoid
  | .tanh => Real.tanh


-- ====================================  `InputOrderMethod`  ==================================== --
-- Authors:       Claude Opus 5.5
-- Written:       03-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- CORA's `method` of `getInputNeuronOrder`: `'in-order'`, `'sensitivity'`, `'snake'`. -/
inductive InputOrderMethod where
  | inOrder
  | sensitivity
  | snake


-- ===================================  `LineJacobian.Holds`  =================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Each of six brackets holds its derivative of a line. -/
def LineJacobian.Holds {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋]
    (I : LineJacobian (Float.Bracket 𝕋)) (J : LineJacobian ℝ) : Prop :=
  I.slopeL.Holds J.slopeL ∧ I.slopeU.Holds J.slopeU ∧ I.offsetL.Holds J.offsetL ∧
    I.offsetU.Holds J.offsetU ∧ I.errorL.Holds J.errorL ∧ I.errorU.Holds J.errorU

end CORALean


namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ====================================  `Bracket.Decides`  ===================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- An answered test is right: `t` is the truth of `P`, or open. -/
def Bracket.Decides (t : Option Bool) (P : Prop) : Prop := ∀ v, t = some v → (v = true ↔ P)


-- =====================================  `EnclosesScalar`  ===================================== --
-- Authors:       Claude Opus 5.5
-- Written:       12-October-2026
-- Last update:   ---
-- Reviewed:      15-October-2026 (Tobias Ladner)

/-- `EnclosesScalar E f`: for every box `I` and every real `x` in it, `f x` lies in the box `E I`.
It is what an activation's stored enclosure owes the real activation or derivative it stands for. -/
def EnclosesScalar (E : Interval 𝕋 → Interval 𝕋) (f : ℝ → ℝ) : Prop :=
  ∀ (I : Interval 𝕋) (x : ℝ), toReal I.inf ≤ x → x ≤ toReal I.sup →
    toReal (E I).inf ≤ f x ∧ f x ≤ toReal (E I).sup


-- =================================  `SetBasedNet.RowsHoldAt`  ================================= --
-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Whether the rows `a β ≤ e` over the first `m` factors of a zonotope, each its coefficients (zero
beyond its size) and its offset, hold at the weights `β`. -/
def SetBasedNet.RowsHoldAt (rows : List (Array 𝕋 × 𝕋)) (m : ℕ) (β : ℕ → ℝ) : Prop :=
  ∀ R ∈ rows, ∑ g ∈ Finset.range m, toReal (R.1.getD g zero) * β g ≤ toReal R.2

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
