module

public import CORALean.NN.Definitions.CrownChain
public import CORALean.NN.Layers.Definitions.Relu
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# What a chain maps to what

The exact values along a chain, within its bounds: `F.Traces x y` where `x` is mapped to `y`, every
layer's input lies in its bounds, and there the layer's data hold: a relaxation encloses some
function `σ` on every box within the bounds, which cutting them keeps, and a product lies within its
line. A chain without a relaxation has the ReLU for `σ`.

## Inputs
* none

## Output
* the relation between inputs and outputs
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


/-- `σ` at the entries that are not carried. -/
noncomputable def CrownChain.mapUnless {n : ℕ} (p : Fin n → Bool) (σ : ℝ → ℝ) (x : Vec ℝ n) :
    Vec ℝ n :=
  fun i => if p i then x i else σ (x i)

/-- The products of the operands, the last `q + q` entries, then zeros; the others carried. -/
noncomputable def CrownChain.productAfter {c q : ℕ} (x : Vec ℝ (c + (q + q))) :
    Vec ℝ (c + (q + q)) :=
  Fin.addCases (fun i => x (Fin.castAdd _ i)) (Fin.addCases
    (fun i => x (Fin.natAdd c (Fin.castAdd q i)) * x (Fin.natAdd c (Fin.natAdd q i))) fun _ => 0)

/-- What the lines of a layer need of `σ` on every box within `[l, u]`. -/
def CrownChain.LinesHold {n : ℕ} (p : Fin n → Bool) (R : Option (Relaxation 𝕋)) (σ : ℝ → ℝ)
    (l u : Vec 𝕋 n) : Prop :=
  match R with
  | none => σ = Real.relu
  | some R => ∀ i, p i = false → ∀ (a b : 𝕋) (t : ℝ), toReal (l i) ≤ toReal a →
      toReal b ≤ toReal (u i) → toReal a ≤ t → t ≤ toReal b →
        |σ t - (toReal (R.slope a b) * t + toReal (R.offset a b))| ≤ toReal (R.error a b)

/-- The exact softmax layer: `1 / max(W e + b, 1)` for the exponentials `e`. -/
noncomputable def SoftmaxLayer.apply {n m : ℕ} (S : SoftmaxLayer 𝕋 n m) (x : Vec ℝ n) :
    Vec ℝ m :=
  CrownChain.mapUnless S.p' (fun t => 1 / max t 1)
    fun i => ∑ j, toReal (S.W i j) * CrownChain.mapUnless S.p Real.exp x j + toReal (S.b i)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The chain maps `x` to `y`, every layer within its bounds and its data valid. -/
def CrownChain.Traces : {n k : ℕ} → CrownChain 𝕋 n k → Vec ℝ n → Vec ℝ k → Prop
  | _, _, .nil, x, y => y = x
  | _, _, .linear W b rest, x, y => rest.Traces (fun i => ∑ j, toReal (W i j) * x j + toReal (b i))
      y
  | _, _, .act p R l u rest, x, y => (∀ i, toReal (l i) ≤ x i ∧ x i ≤ toReal (u i)) ∧
      ∃ σ, CrownChain.LinesHold p R σ l u ∧ rest.Traces (CrownChain.mapUnless p σ x) y
  | _, _, .product (c := c) (q := q) l u m bl bu w rest, x, y =>
      -- the entries in their bounds, each product within the line
      0 ≤ toReal w ∧ (∀ i, toReal (l i) ≤ x i ∧ x i ≤ toReal (u i)) ∧
      (∀ i : Fin q, let a := Fin.natAdd c (Fin.castAdd q i)
        let b := Fin.natAdd c (Fin.natAdd q i)
        let r := x a * x b - (toReal (m (Fin.castAdd q i)) * x a + toReal (m (Fin.natAdd q i)) * x
          b)
        toReal (bl (Fin.castAdd q i)) ≤ r ∧ r ≤ toReal (bu (Fin.castAdd q i))) ∧
      (∀ i : Fin q, toReal (bl (Fin.natAdd q i)) ≤ 0 ∧ 0 ≤ toReal (bu (Fin.natAdd q i))) ∧
      rest.Traces (CrownChain.productAfter x) y
  | _, _, .softmax S rest, x, y => 0 ≤ toReal S.w₁ ∧ 0 ≤ toReal S.w₂ ∧
      -- the arguments of the exponentials and their sums in their bounds
      (∀ i, toReal (S.l i) ≤ x i ∧ x i ≤ toReal (S.u i)) ∧
      (∀ i, let z := ∑ j, toReal (S.W i j) * CrownChain.mapUnless S.p Real.exp x j + toReal (S.b i)
        toReal (S.l' i) ≤ z ∧ z ≤ toReal (S.u' i)) ∧
      CrownChain.LinesHold S.p (some S.R) Real.exp S.l S.u ∧
      CrownChain.LinesHold S.p' (some S.R') (fun t => 1 / max t 1) S.l' S.u' ∧ rest.Traces
        (S.apply x) y

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
