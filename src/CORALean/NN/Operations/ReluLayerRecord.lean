module

public import CORALean.NN.Operations.ReluLayerEncloseLayer
public import CORALean.NN.Operations.ReluLayerOutDim
public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Layers.Operations.CrownNeuronLines
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Interval.Float.Operations.Materialise

@[expose] public section

/-!
# The record of a ReLU chain's forward pass

What CORA.cpp's `ZonoNet::forward` records for CROWN's backward bound (`ZonoLayerRecord`): per ReLU
layer the bounds `[l, u]` of its inputs over the set, read off the zonotope before the layer's
lines, with CROWN's lines there. The set goes on by the chords' lines, as in
`ReluLayer.encloseChain`.

## Inputs
* `n` – the inputs
* `L` – the layers
* `s` – the neurons whose errors get a generator, one entry per ReLU layer; all where it ends
* `Z` – the input set

## Output
* the chain of the layers' maps and ReLUs with their bounds and lines
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluLayer.record (n : ℕ) (L : List (ReluLayer 𝕋)) (s : List (GraphSlots 𝕋))
    (Z : Zonotope (Vec 𝕋 n)) :
    CrownNet 𝕋 n (ReluLayer.outDim n L) :=
  match L with
  | [] => .nil
  | L :: rest =>
    if h : L.c = n then
      let X : Zonotope (Vec 𝕋 L.c) := h ▸ Z
      -- the layers after it, from its output set
      let next := ReluLayer.record L.m rest (if L.relu then s.tail else s)
        (L.encloseLayer (s.headD .all) #[] X)
      -- the bounds of `W x + b` over the set
      let I :=
        (({ L with relu := false } : ReluLayer 𝕋).encloseLayer .all #[] X).interval.materialise
      let lines := Vector.ofFn fun i : Fin L.m =>
        crownNeuronLines (L.pass i) none (I.inf i) (I.sup i)
      cast (by rw [ReluLayer.outDim, if_pos h, h]) (CrownNet.linear L.W L.b (if L.relu then
        .act L.pass I.inf I.sup (fun i => (lines.get i).1) (fun i => (lines.get i).2.1)
          (fun i => (lines.get i).2.2.1) (fun i => (lines.get i).2.2.2) next else next))
    else cast (by rw [ReluLayer.outDim, if_neg h]) (CrownNet.nil (𝕋 := 𝕋) (n := n))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
