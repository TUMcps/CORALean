module

public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# `SetBasedNet.Split`: what an open box of the set-based verification is split by

A split of [1, Alg. 1, l. 15] is a linear form over the factors of the box's output set and the cuts
between its pieces, which cover the factors at any row and any cuts: an input split takes a unit
row. Or it is a neuron, split into its two sides of zero, which the children remember. Neither needs
a proof, so `SetBasedNet.verify` takes the splits from a function of any kind: a heuristic, or the
choices that CORA.cpp made (its scores by the gradient of the F-radius, `exact_backprop`).

## Inputs
* `𝕋` – the dtype
* `n` – the inputs
* `k` – the outputs

## Output
* the type of a split, and of a choice of splits

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- A split: the row of a linear form over the factors (zero beyond its size) and the cuts between
its pieces (zero beyond their number), or neuron `i` before ReLU `l` at zero. -/
inductive SetBasedNet.Split (𝕋 : Type) where
  | form (row : Array 𝕋) (cuts : List 𝕋)
  | neuron (l i : ℕ)

/-- A side of a neuron's input: its ReLU layer, its number there, both from 0, and whether the input
is at least zero (`true`) or at most zero. -/
abbrev SetBasedNet.Side : Type := ℕ × ℕ × Bool

/-- A choice of splits: from the batch's number, the position among its open boxes, the input
dimensions with a generator, the box's center and radii, the sides it remembers, and its output
set. -/
abbrev SetBasedNet.SplitChoice (𝕋 : Type) (n k : ℕ) : Type :=
  ℕ → ℕ → List (Fin n) → Vector 𝕋 n → Vector 𝕋 n → List SetBasedNet.Side → Zonotope (Vec 𝕋 k) →
    List (SetBasedNet.Split 𝕋)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
