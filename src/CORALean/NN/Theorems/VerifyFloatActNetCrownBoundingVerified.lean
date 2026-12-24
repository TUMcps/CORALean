module

public import CORALean.NN.Theorems.VerifyFloatVerified
public import CORALean.NN.Theorems.ActNetEnclosuresEncloses
public import CORALean.NN.Theorems.ActNetCrownBoundingKeepsReached

@[expose] public section

/-!
# `SetBasedNet.verify` on a chain with sigmoid or tanh with CROWN's bound

The oracle's `neuralNetwork.verifyZonotack` with `backward_bound` or `zonotope-alpha` runs [1, Alg.
1] with `ActNet.enclosures` and `ActNet.crownBounding` on a chain that has a sigmoid or tanh layer.
At a sound dtype, a `VERIFIED` run leaves no input of a case's box whose output under the real
network (`ActNet.eval`) lies in a polytope of that case, up to the margin.

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `N` – the chain
* `gens` – the input dimensions with a generator
* `splits` – the splits of an open box
* `Φ` – the network over floats, for the candidates
* `round32` – the roundings to binary32
* `lo` – the lower ends of the boxes, one per case
* `hi` – their upper ends
* `A` – rows of the unsafe polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `o` – the options
* `so` – `backward_bound` and the ascent's numbers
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

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {P K : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.verify_actNet_crown_verified {n k : ℕ} (N : ActNet 𝕋 n k) (gens : List (Fin n))
    (splits : SetBasedNet.SplitChoice 𝕋 n k) (Φ : Vec 𝕋 n → Vec 𝕋 k)
    (round32 : SetBasedNet.Round32 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) (so : SetBasedNet.SlopeOptions 𝕋)
    (hv : (SetBasedNet.verify (N.enclosures gens splits)
      (N.crownBounding gens A b pc o.margin so) Φ round32 lo hi A b pc o).verified = true)
    {c : ℕ} {l u : Vec 𝕋 n} (hl : lo[c]? = some l) (hu : hi[c]? = some u) {z : Vec ℝ n}
    (hz : ∀ j, toReal (l j) ≤ z j ∧ z j ≤ toReal (u j)) {p : Fin P}
    (hpc : pc p = c) :
    ∃ i, toReal o.margin < ∑ j, toReal (A p i j) * N.eval z j - toReal (b p i) :=
  SetBasedNet.verify_verified (N.enclosures_encloses gens splits)
    (N.crownBounding_keepsReached gens A b pc o.margin so) Φ round32 lo hi hv hl hu hz hpc

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
