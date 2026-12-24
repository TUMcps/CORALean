module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# Orders of summation and the values computed in them

A sum of `n` terms can be computed from left to right, in blocks, over the lanes of a vector
register or pairwise. Each of these orders is a binary tree with the terms at its leaves.
`SumTree.IsComputed` says that a number comes out of such a computation when every operation rounds
with a relative error `u` and an absolute error `η`, the model of rounding to nearest with
underflow.

## Inputs
* `ι` – names of the terms

## Output
* orders of summation
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- An order of summation: which partial sums are added to which. -/
inductive SumTree (ι : Type)
  /-- The term `i`. -/
  | leaf (i : ι)
  /-- The sum of two partial sums. -/
  | node (l r : SumTree ι)

/-- The terms, from the first to the last. -/
def SumTree.leaves {ι : Type} : SumTree ι → List ι
  | .leaf i => [i]
  | .node l r => l.leaves ++ r.leaves

/-- `v` is a value computed for the sum in this order: every term and every addition is rounded with
an error of at most `u` times the exact value and `η`. An exact term or a fused product fits too. -/
inductive SumTree.IsComputed {ι : Type} (u η : ℝ) (x : ι → ℝ) : SumTree ι → ℝ → Prop
  /-- A term, stored or rounded. -/
  | leaf {i : ι} {v : ℝ} (h : |v - x i| ≤ u * |x i| + η) : IsComputed u η x (.leaf i) v
  /-- An addition of two computed partial sums. -/
  | node {l r : SumTree ι} {a b v : ℝ} (ha : IsComputed u η x l a) (hb : IsComputed u η x r b)
      (h : |v - (a + b)| ≤ u * |a + b| + η) : IsComputed u η x (.node l r) v

/-- Every order has at least one term. -/
theorem SumTree.one_le_length_leaves {ι : Type} (t : SumTree ι) : 1 ≤ t.leaves.length := by
  induction t with
  | leaf => simp [SumTree.leaves]
  | node l r h₁ h₂ => simp only [SumTree.leaves, List.length_append]; omega

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
