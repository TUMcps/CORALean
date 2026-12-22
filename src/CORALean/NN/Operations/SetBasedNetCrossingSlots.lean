module

public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Definitions.GraphSlots
public import CORALean.NN.Operations.ReluLayerRecord
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A generator for the error of every crossing neuron

CORA.cpp's `aux_relu_bab_slots`: the slots of the root of a branch and bound of ReLU splits. Per
ReLU layer as many generators as neurons cross at the first box, counted twice, the second time
with the first counts.

## Inputs
* `n` – the inputs
* `L` – the layers
* `Z` – the set of the inputs

## Output
* the neurons whose errors get a generator, per ReLU layer
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The crossing neurons of every ReLU layer. -/
@[step_of SetBasedNet.crossingSlots]
def SetBasedNet.step_crossing {n k : ℕ} : CrownNet 𝕋 n k → List ℕ
  | .nil => []
  | .linear _ _ rest => SetBasedNet.step_crossing rest
  | .split _ rest => SetBasedNet.step_crossing rest
  | .act p l u _ _ _ _ rest =>
    (List.finRange _).countP (fun i =>
      !p i && ltStrict (l i) zero && ltStrict zero (u i)) ::
      SetBasedNet.step_crossing rest


-- =====================================  MAIN DEFINITION  ====================================== --

def SetBasedNet.crossingSlots (n : ℕ) (L : List (ReluLayer 𝕋)) (Z : Zonotope (Vec 𝕋 n)) :
    List (GraphSlots 𝕋) :=
  let slots (F : CrownNet 𝕋 n (ReluLayer.outDim n L)) := (SetBasedNet.step_crossing F).map fun m =>
    GraphSlots.largest m #[]
  slots (ReluLayer.record n L (slots (ReluLayer.record n L [] Z)) Z)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
