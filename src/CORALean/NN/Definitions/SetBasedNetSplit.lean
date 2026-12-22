module

public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# `SetBasedNet.Split`: what an open box of the set-based verification is split by

A split of [1, Alg. 1, l. 15] is a linear form over the factors of the box's output set and the cuts
between its pieces: an input split takes a unit row, a neuron split the neuron's generators with the
cut at `0 - c`. The pieces cover the factors at any row and any cuts, so nothing here needs a proof,
and `SetBasedNet.verify` takes the splits from a function of any kind: a heuristic, or the choices
that CORA.cpp made (its scores by the gradient of the F-radius, `exact_backprop`).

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
its pieces (zero beyond their number). -/
structure SetBasedNet.Split (𝕋 : Type) where
  row : Array 𝕋
  cuts : List 𝕋

/-- A choice of splits: from the batch's number, the position among its open boxes, the input
dimensions with a generator, the box's center and radii, and its output set. -/
abbrev SetBasedNet.SplitChoice (𝕋 : Type) (n k : ℕ) : Type :=
  ℕ → ℕ → List (Fin n) → Vector 𝕋 n → Vector 𝕋 n → Zonotope (Vec 𝕋 k) →
    List (SetBasedNet.Split 𝕋)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
