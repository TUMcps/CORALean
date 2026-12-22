module

public import CORALean.NN.Operations.ReluLayerEncloseLayer
public import CORALean.NN.Operations.ReluLayerOutDim
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The ReLU rows of a chain's enclosure (CORA's `num_relu_constraints`)

For the output `o` and the input `v` of a ReLU neuron, `o ≥ 0` and `o ≥ v`, which its linear
relaxation forgets, are two rows over the factors of the enclosure `ReluLayer.encloseChain`: with
`o = c_o + G_o β + e_o` and `v = c_v + G_v β + e_v`,
`-G_o β ≤ c_o + sup e_o` and `(G_v - G_o) β ≤ (c_o + sup e_o) - (c_v + inf e_v)`. CORA.cpp's
`relu_constraint_faces` `"cora"`, bit for bit at round-to-nearest. They are constraints of
[1, Prop. 2] beside the output's. Which neurons get rows is a free choice.

## Inputs
* `n` – the inputs
* `L` – the layers
* `s` – the neurons whose errors get a generator, one entry per ReLU layer
* `neurons` – the neurons with rows, each its ReLU layer and its number there
* `Z` – the input set

## Output
* the rows, each its coefficients and its offset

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

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The two rows of neuron `i`, from the layer's set `V` before the ReLU and `Y` after it. -/
@[step_of ReluLayer.reluRows]
def ReluLayer.step_neuronRows {m : ℕ} (V Y : Zonotope (Vec 𝕋 m)) (i : Fin m) :
    List (Array 𝕋 × 𝕋) :=
  let top := addUp (Y.c i) (Y.I_error.sup i)
  let v (g : Fin Y.h) : 𝕋 := if h : g.val < V.h then V.G ⟨g.val, h⟩ i else zero
  [(Array.ofFn fun g => neg (Y.G g i), top),
    (Array.ofFn fun g => addUp (neg (Y.G g i)) (v g),
      addUp (subUp top (addDown (V.c i) (V.I_error.inf i)))
        (sumUp fun g => subUp (addUp (neg (Y.G g i)) (v g)) (addDown (neg (Y.G g i)) (v g))))]


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluLayer.reluRows (n : ℕ) (L : List (ReluLayer 𝕋)) (s : List (GraphSlots 𝕋))
    (neurons : List (ℕ × ℕ)) (Z : Zonotope (Vec 𝕋 n)) : List (Array 𝕋 × 𝕋) :=
  match L with
  | [] => []
  | L :: rest =>
    if neurons.isEmpty then [] else
    if h : L.c = n then
      let X : Zonotope (Vec 𝕋 L.c) := h ▸ Z
      let Y := L.encloseLayer (s.headD .all) #[] X
      if L.relu then
        -- the rows of this layer's neurons, then those of the layers after it
        let V := ({ L with relu := false } : ReluLayer 𝕋).encloseLayer .all #[] X
        (neurons.flatMap fun (l, i) => if h : l = 0 ∧ i < L.m then
            if L.pass ⟨i, h.2⟩ then [] else ReluLayer.step_neuronRows V Y ⟨i, h.2⟩ else []) ++
          ReluLayer.reluRows L.m rest s.tail
            (neurons.filterMap fun (l, i) => if l = 0 then none else some (l - 1, i)) Y
      else ReluLayer.reluRows L.m rest s neurons Y
    else []

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
