module

public import CORALean.Global.Float.SumTree
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Affine layers and ReLUs, computed with rounding

A chain of layers `x ↦ W x + b`, each with a ReLU or not, its exact value `eval`, the values
`IsComputed` that come out of an evaluation where every product and addition is rounded (each entry
summed in an order of its own, `SumTree`), and the `margin` that bounds their distance from the
magnitudes of the weights alone, with `γ_k = k u / (1 - k u)` and the underflow. `double` is the
chain on the lower and upper ends of a box, interval bound propagation: a row of a property is a
last layer of the chain.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation
* `x` – point

## Output
* the network, its values and the margin
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float

variable {n m k : ℕ}


-- ========================================  MAIN TYPE  ========================================= --

/-- Layers `W x + b`, each followed by a ReLU if `relu`. -/
inductive AffineReluNet : ℕ → ℕ → Type
  /-- No layer. -/
  | nil (n : ℕ) : AffineReluNet n n
  /-- A layer in front of a network. -/
  | cons {n m k : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (relu : Bool)
      (rest : AffineReluNet m k) : AffineReluNet n k

namespace AffineReluNet

/-- The activation of a layer. -/
noncomputable def act (relu : Bool) (t : ℝ) : ℝ := if relu then max t 0 else t

/-- The exact value of the network. -/
noncomputable def eval : {n k : ℕ} → AffineReluNet n k → (Fin n → ℝ) → Fin k → ℝ
  | _, _, .nil _, x => x
  | _, _, .cons W b relu rest, x => rest.eval fun i => act relu ((∑ j, W i j * x j) + b i)

/-- The terms of entry `i` of a layer: the bias and the products. -/
noncomputable def terms (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (i : Fin m) :
    Option (Fin n) → ℝ
  | none => b i
  | some j => W i j * x j

/-- `y` is a value computed for the network at `x`: every entry of every layer is the sum of its
rounded terms in some order, the ReLU is exact. -/
inductive IsComputed (u η : ℝ) : {n k : ℕ} → AffineReluNet n k → (Fin n → ℝ) → (Fin k → ℝ) → Prop
  /-- No layer computes nothing. -/
  | nil {n : ℕ} (x : Fin n → ℝ) : IsComputed u η (.nil n) x x
  /-- A layer's entries `z`, then the rest. -/
  | cons {n m k : ℕ} {W : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {relu : Bool}
      {rest : AffineReluNet m k} {x : Fin n → ℝ} {z : Fin m → ℝ} {y : Fin k → ℝ}
      (h : ∀ i, ∃ t : SumTree (Option (Fin n)), t.leaves.Perm Finset.univ.toList ∧
        t.IsComputed u η (terms W b x i) (z i))
      (hr : IsComputed u η rest (fun i => act relu (z i)) y) :
      IsComputed u η (.cons W b relu rest) x y

/-- `γ_k = k u / (1 - k u)`. -/
noncomputable def gamma (u : ℝ) (k : ℕ) : ℝ := k * u / (1 - k * u)

/-- Every layer has few enough terms for `γ`. -/
def IsSmall (u : ℝ) : {n k : ℕ} → AffineReluNet n k → Prop
  | _, _, .nil _ => True
  | n, _, .cons _ _ _ rest => ((n + 1 : ℕ) : ℝ) * u < 1 ∧ rest.IsSmall u

/-- The margin of the rounding, from the magnitudes `r` of the exact inputs and the errors `e` of
the computed ones, through the absolute values of the weights. -/
noncomputable def margin (u η : ℝ) :
    {n k : ℕ} → AffineReluNet n k → (Fin n → ℝ) → (Fin n → ℝ) → Fin k → ℝ
  | _, _, .nil _, _, e => e
  | n, _, .cons W b _ rest, r, e =>
    rest.margin u η (fun i => (∑ j, |W i j| * r j) + |b i|) fun i =>
      gamma u (n + 1) * ((∑ j, |W i j| * (r j + e j)) + |b i|)
        + (2 * n + 1) * η * (1 + gamma u (n + 1)) + ∑ j, |W i j| * e j

/-- The network on the lower ends (first half) and the upper ends of a box: the positive part of a
weight reads the same end, the negative part the other one. Noncomputable: the maximum of reals. -/
noncomputable def double : {n k : ℕ} → AffineReluNet n k → AffineReluNet (n + n) (k + k)
  | _, _, .nil n => .nil (n + n)
  | _, _, .cons W b relu rest =>
    .cons ((Matrix.fromBlocks (W.map (max · 0)) (W.map (min · 0)) (W.map (min · 0))
      (W.map (max · 0))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) (Fin.append b b) relu
      rest.double

end AffineReluNet

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
