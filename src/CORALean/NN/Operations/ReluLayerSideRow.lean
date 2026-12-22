module

public import CORALean.NN.Definitions.SetBasedNetSplit
public import CORALean.NN.Operations.ReluLayerEncloseLayer

@[expose] public section

/-!
# `ReluLayer.sideRow`: the row of a side of a neuron

A neuron's input is `v = c + G β + e` over the factors `β` of the chain's enclosure, `e` in the
error box. So `v ≤ 0` gives the row `G β ≤ -c - inf e`, and `v ≥ 0` the row `-G β ≤ c + sup e`: a
constraint of [1, Prop. 2] that every input on the side meets. Without the error the two rows cut
the factors at `-c`, CORA's neuron split.

## Inputs
* `n` – the inputs
* `L` – the layers
* `s` – the neurons whose errors get a generator, one entry per ReLU layer
* `Z` – the input set
* `a` – the side: the ReLU layer, the neuron, whether at least zero

## Output
* the coefficients and the offset, none for a neuron that is not there or carried on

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


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluLayer.sideRow (n : ℕ) (L : List (ReluLayer 𝕋)) (s : List (GraphSlots 𝕋))
    (Z : Zonotope (Vec 𝕋 n)) (a : SetBasedNet.Side) : Array 𝕋 × 𝕋 :=
  match L with
  | [] => (#[], zero)
  | L :: rest =>
    if h : L.c = n then
      let X : Zonotope (Vec 𝕋 L.c) := h ▸ Z
      if L.relu && a.1 = 0 then
        if hi : a.2.1 < L.m then
          if L.pass ⟨a.2.1, hi⟩ then (#[], zero) else
          -- the set before the ReLU
          let V := ({ L with relu := false } : ReluLayer 𝕋).encloseLayer .all #[] X
          let i : Fin L.m := ⟨a.2.1, hi⟩
          if a.2.2 then (Array.ofFn fun g => neg (V.G g i), addUp (V.c i) (V.I_error.sup i))
          else (Array.ofFn fun g => V.G g i, subUp (subUp zero (V.c i)) (V.I_error.inf i))
        else (#[], zero)
      else ReluLayer.sideRow L.m rest (if L.relu then s.tail else s)
        (L.encloseLayer (s.headD .all) #[] X) (if L.relu then (a.1 - 1, a.2) else a)
    else (#[], zero)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
