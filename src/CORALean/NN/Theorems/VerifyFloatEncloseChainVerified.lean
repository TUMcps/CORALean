module

public import CORALean.NN.Theorems.SetBasedNetDropEmptyKeepsReached
public import CORALean.NN.Theorems.VerifyFloatVerified
public import CORALean.NN.Theorems.ReluLayerEnclosuresEncloses
public import CORALean.NN.Theorems.SetBasedNetZonotopeBoundingKeepsReached

@[expose] public section

/-!
# `SetBasedNet.verify` on a ReLU chain: `VERIFIED` holds for the real network

The oracle's `neuralNetwork.verifyZonotack` runs [1, Alg. 1] (`SetBasedNet.verify`) with the
enclosure `ReluLayer.encloseChain` of its layers. At a sound dtype, a `VERIFIED` run leaves no input
of a case's box whose output under the real network (`ReluLayer.chainReal`: `W x + b`, then `relu`
where the layer has one, the weights read exactly) lies in a polytope of that case, up to the
margin: `SetBasedNet.verify_verified` with its hypothesis discharged by
`ReluLayer.encloseChain_enclosesSharing`. With a margin of at least zero the output avoids every
such polytope `A_p y ≤ b_p`. `Φ` and `round32` only choose candidates and need nothing.

## Inputs
* `n` – the inputs
* `L` – the layers
* `gens` – the input dimensions with a generator in the check
* `slots` – the neurons whose errors get a generator there
* `openGens` – the input dimensions with a generator in an open box
* `openSlots` – the neurons there
* `openNeurons` – the neurons with ReLU rows there
* `splits` – the splits of an open box
* `Φ` – the network over floats, for the candidates
* `round32` – the roundings to binary32
* `lo` – the lower ends of the boxes, one per case
* `hi` – their upper ends
* `A` – rows of the unsafe polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `o` – the options
* `c` – a case
* `l` – its box's lower end
* `u` – its box's upper end
* `z` – an input in the box
* `p` – a polytope of case `c`

## Hypotheses
* `hv` – the run is `VERIFIED`
* `hl` – `l` is case `c`'s lower end
* `hu` – `u` is its upper end
* `hz` – `z` lies in the box `[l, u]`
* `hpc` – `p` is of case `c`

## Conclusion
* a row of `p` is above the margin at the real network's output of `z`

## References
* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {P K : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.verify_encloseChain_verified (n : ℕ) (L : List (ReluLayer 𝕋))
    (gens : List (Fin n)) (slots : List (GraphSlots 𝕋))
    (openGens : Vector 𝕋 n → Vector 𝕋 n → List (Fin n))
    (openSlots : Vector 𝕋 n → List (GraphSlots 𝕋))
    (openNeurons : ℕ → ℕ → Vector 𝕋 n → Zonotope (Vec 𝕋 n) → List (ℕ × ℕ))
    (splits : SetBasedNet.SplitChoice 𝕋 n (ReluLayer.outDim n L))
    (Φ : Vec 𝕋 n → Vec 𝕋 (ReluLayer.outDim n L)) (round32 : SetBasedNet.Round32 𝕋)
    (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K (ReluLayer.outDim n L)) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋)
    (hv : (SetBasedNet.verify
      (ReluLayer.enclosures n L gens slots openGens openSlots openNeurons splits)
      (SetBasedNet.dropEmpty n L gens slots (SetBasedNet.zonotopeBounding K o.margin pc))
      Φ round32 lo hi A b pc o).verified = true)
    {c : ℕ} {l u : Vec 𝕋 n} (hl : lo[c]? = some l) (hu : hi[c]? = some u) {z : Vec ℝ n}
    (hz : ∀ j, toReal (l j) ≤ z j ∧ z j ≤ toReal (u j)) {p : Fin P}
    (hpc : pc p = c) : -- --- CONCL ---
    ∃ i, toReal o.margin <
      ∑ j, toReal (A p i j) * ReluLayer.chainReal n L z j - toReal (b p i) := by -- --- PROOF ---
  exact SetBasedNet.verify_verified
    (ReluLayer.enclosures_encloses n L gens slots openGens openSlots openNeurons splits)
    (SetBasedNet.dropEmpty_keepsReached L gens slots
      (SetBasedNet.zonotopeBounding_keepsReached _ _ A b pc o.margin)) Φ round32 lo hi hv hl hu
    hz hpc

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
