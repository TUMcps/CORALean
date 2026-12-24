module

public import CORALean.NN.Theorems.VerifyCrownBabVerified
public import CORALean.NN.Theorems.ReluGraphLayersRow

@[expose] public section

/-!
# A run that splits ReLUs proves the property of a network with skip connections

The run on the graph's layers ends verified: then at every input of a case's box, every polytope of
the case has a row above the margin at the output of the acyclic network with additions that the
graph stands for (`ReluGraph.network`, its weights read as reals). `verifyCrownBab_verified` on the
layers, whose rows are the graph's (`ReluGraph.layers_row`).

## Inputs
* `n` – the inputs
* `k` – the outputs
* `G` – the network
* `gens` – the input dimensions with a generator
* `Φ` – the network over floats
* `round32` – the roundings to binary32
* `lo` – the lower ends of the boxes
* `hi` – their upper ends
* `A` – rows of the unsafe polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `o` – the options
* `guides` – where the numbers and the neurons split next come from
* `c` – a case
* `l` – its box's lower end
* `u` – its box's upper end
* `z` – an input in the box
* `p` – a polytope of case `c`

## Hypotheses
* `hv` – the run is verified
* `hl` – `l` is case `c`'s lower end
* `hu` – `u` is its upper end
* `hz` – `z` lies in the box `[l, u]`
* `hpc` – `p` is of case `c`

## Conclusion
* a row of `p` is above the margin at the output of `z` under the network with real weights
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {P : ℕ} {K : Fin P → ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.verifyCrownBab_graph_verified (n : ℕ) {k : ℕ} (G : ReluGraph 𝕋 [n] k)
    (gens : List (Fin n)) (Φ : Vec 𝕋 n → Vec 𝕋 (ReluLayer.outDim n G.layers))
    (round32 : SetBasedNet.Round32 𝕋)
    (lo hi : List (Vec 𝕋 n))
    (A : (p : Fin P) → Mat 𝕋 (K p) (ReluLayer.outDim n G.layers))
    (b : (p : Fin P) → Vec 𝕋 (K p)) (pc : Fin P → ℕ)
    (o : CrownBab.VerifyOptions 𝕋) (guides : CrownBab.Guides 𝕋)
    (hv : (SetBasedNet.verifyCrownBab n G.layers gens Φ round32 lo hi A b pc o guides).1 =
      .verified)
    {c : ℕ} {l u : Vec 𝕋 n} (hl : lo[c]? = some l) (hu : hi[c]? = some u) {z : Vec ℝ n}
    (hz : ∀ j, toReal (l j) ≤ z j ∧ z j ≤ toReal (u j)) {p : Fin P}
    (hpc : pc p = c) : -- --- CONCL ---
    ∃ i, toReal o.margin < ∑ j, toReal (A p i (Fin.cast (G.layers_chainReal z).fst.symm j)) *
      G.network.eval (GraphEnv.cons z fun p => p.elim0) j - toReal (b p i) := by -- --- PROOF ---
  obtain ⟨i, hi⟩ :=
    SetBasedNet.verifyCrownBab_verified n G.layers gens Φ round32 lo hi A b pc o guides hv hl hu hz
      hpc
  exact ⟨i, by rwa [G.layers_row (A p i)] at hi⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
