module

public import CORALean.NN.Theorems.VerifyFloatCrownBoundingVerified
public import CORALean.NN.Theorems.ReluGraphLayersRow

@[expose] public section

/-!
# `SetBasedNet.verify` with CROWN's backward bound and optimized slopes: skip connections

A `VERIFIED` run on the layers of a graph (`ReluGraph.layers`) holds for the acyclic network with
additions that the graph stands for, its weights read as reals:
`verify_crownBounding_verified` on the layers, whose rows are the graph's (`ReluGraph.layers_row`).

## Inputs
* `n` – the inputs
* `k` – the outputs
* `G` – the network
* `gens` – the input dimensions with a generator in the check
* `slots` – the neurons whose errors get a generator there
* `openGens` – the input dimensions with a generator in an open box
* `openSlots` – the neurons there
* `openNeurons` – the neurons with ReLU rows there
* `splits` – the splits of an open box
* `Φ` – the network over floats, for the candidates
* `round32` – the rounding to binary32
* `lo` – the lower ends of the boxes, one per case
* `hi` – their upper ends
* `A` – rows of the unsafe polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `o` – the options
* `s` – the bounding's options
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
* a row of `p` is above the margin at the output of `z` under the network with real weights
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {P K : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.verify_crownBounding_graph_verified (n : ℕ) {k : ℕ} (G : ReluGraph 𝕋 [n] k)
    (gens : List (Fin n)) (slots : List (GraphSlots 𝕋))
    (openGens : Vector 𝕋 n → Vector 𝕋 n → List (Fin n))
    (openSlots : Vector 𝕋 n → List (GraphSlots 𝕋))
    (openNeurons : ℕ → ℕ → Vector 𝕋 n → Zonotope (Vec 𝕋 n) → List (ℕ × ℕ))
    (splits : SetBasedNet.SplitChoice 𝕋 n (ReluLayer.outDim n G.layers))
    (Φ : Vec 𝕋 n → Vec 𝕋 (ReluLayer.outDim n G.layers)) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K (ReluLayer.outDim n G.layers)) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) (s : SetBasedNet.SlopeOptions 𝕋)
    (hv : (SetBasedNet.verify
      (ReluLayer.enclosures n G.layers gens slots openGens openSlots openNeurons splits)
      (SetBasedNet.dropEmpty n G.layers gens slots
        (SetBasedNet.crownBounding n G.layers gens slots A b pc o.margin s)) Φ round32 lo hi A b pc
      o).verified = true)
    {c : ℕ} {l u : Vec 𝕋 n} (hl : lo[c]? = some l) (hu : hi[c]? = some u) {z : Vec ℝ n}
    (hz : ∀ j, toReal (l j) ≤ z j ∧ z j ≤ toReal (u j)) {p : Fin P}
    (hpc : pc p = c) : -- --- CONCL ---
    ∃ i, toReal o.margin < ∑ j, toReal (A p i (Fin.cast (G.layers_chainReal z).fst.symm j)) *
      G.network.eval (GraphEnv.cons z fun p => p.elim0) j - toReal (b p i) := by -- --- PROOF ---
  obtain ⟨i, hi⟩ :=
    SetBasedNet.verify_crownBounding_verified n G.layers gens slots openGens
      openSlots openNeurons splits Φ round32 lo hi A b pc o s hv hl hu hz hpc
  exact ⟨i, by rwa [G.layers_row (A p i)] at hi⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
