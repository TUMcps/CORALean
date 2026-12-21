module

public import CORALean.NN.Operations.IntervalChainOfReluLayersFloat
public import CORALean.NN.Theorems.IntervalChainBackpropFloatOuter
public import CORALean.NN.Theorems.IntervalChainOfReluLayersFloatEncloses

@[expose] public section

/-!
# The interval backpropagation of a ReLU network encloses its real one

The chain `IntervalChain.ofReluLayers` builds from the layers `{W, b, relu}` stands for the real
ReLU network it reads as (`IntervalChain.reluReal`): the weights read as reals, the ReLU's box
`[max(l, 0), max(u, 0)]` encloses `relu` (it is monotone), and `reluDerEnclosure` encloses its
derivative `1` above zero, `0` elsewhere. `IntervalChain.backprop_outer` then holds with no
hypothesis left: for inputs `p` and output gradients `g` in the boxes `P` and `G`, the real
backpropagation of the ReLU network lies, bound by bound, in the float result.

## Inputs
* `n` – input width
* `L` – the layers
* `P` – boxes of the input bounds
* `p` – real input bounds
* `G` – boxes of the output gradient bounds
* `g` – real output gradient bounds

## Hypotheses
* `hp₁` – the lower input bound lies in its box
* `hp₂` – the upper input bound lies in its box
* `hg₁` – the lower gradient bound lies in its box
* `hg₂` – the upper gradient bound lies in its box

## Conclusion
* the real backpropagation of the ReLU network lies bound by bound in the float result
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem IntervalChain.backprop_ofReluLayers_outer (n : ℕ) (L : List (ReluLayer 𝕋))
    (P : Interval (Vec 𝕋 n) × Interval (Vec 𝕋 n)) (p : Vec ℝ n × Vec ℝ n)
    (G : Interval (Vec 𝕋 (IntervalChain.ofReluLayers n L).1) ×
      Interval (Vec 𝕋 (IntervalChain.ofReluLayers n L).1))
    (g : Vec ℝ (IntervalChain.ofReluLayers n L).1 × Vec ℝ (IntervalChain.ofReluLayers n L).1)
    (hp₁ : p.1 ∈ P.1.toSet) (hp₂ : p.2 ∈ P.2.toSet) (hg₁ : g.1 ∈ G.1.toSet)
    (hg₂ : g.2 ∈ G.2.toSet) : -- --- CONCL ---
    ((IntervalChain.ofReluLayers n L).2.reluReal.backprop p g).1 ∈
        ((IntervalChain.ofReluLayers n L).2.backprop P G).1.toSet ∧
      ((IntervalChain.ofReluLayers n L).2.reluReal.backprop p g).2 ∈
        ((IntervalChain.ofReluLayers n L).2.backprop P G).2.toSet := by -- --- PROOF ---
  exact IntervalChain.backprop_outer (IntervalChain.ofReluLayers_encloses n L) P p G g hp₁ hp₂
    hg₁ hg₂

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
