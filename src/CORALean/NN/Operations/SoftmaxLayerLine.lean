module

public import CORALean.NN.Definitions.CrownChain
public import CORALean.NN.Layers.Operations.ExpArgBound
public import CORALean.NN.Layers.Operations.SoftmaxUpperLine

@[expose] public section

/-!
# The upper line of one output of a softmax layer

CORA.cpp's `priv_softmax_line` at the layer's bounds: `softmaxUpperLine` where output `i` is one of
the reciprocals and its sum has no negative weight or bias, no share of a carried entry and
arguments in the range of the exponential.

## Inputs
* `S` – the layer
* `i` – the output whose line is asked

## Output
* the offset, the scale of the slopes and the exponentials at the middle, none where it does not
  hold
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def SoftmaxLayer.line (S : SoftmaxLayer 𝕋 n m) (i : Fin m) :
    Option (𝕋 × 𝕋 × Vec 𝕋 n) :=
  if !S.p' i && le zero (S.b i) && (List.finRange n).all fun t =>
      if S.p t then le (S.W i t) zero && le zero (S.W i t) else
        le zero (S.W i t) && le (S.u t) (expArgBound S.k) then
    (softmaxUpperLine S.k S.d S.w₁ S.w₂ (S.W i) (S.b i) (S.l' i) (S.u' i)
      (fun t => if S.p t then zero else S.l t) fun t => if S.p t then zero else S.u t).filter
        fun L => le zero L.2.1 && (List.finRange n).all fun t => le zero (L.2.2 t)
  else none

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
