module

public import CORALean.NN.Layers.Operations.CrownNeuronLines
public import CORALean.NN.Operations.ActKindRelaxation
public import CORALean.NN.Operations.ActNetLayerNet
public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Layers.Operations.RelaxationBox

@[expose] public section

/-!
# The record of the forward pass of a chain with an activation per layer, for CROWN's bound

The chain as a `CrownNet`: a linear layer per `W x + b`, then per activation the interval of the set
there and CORA.cpp's lines of `priv_backward_lower`: a ReLU's chord above and its lower slope below
(`crownNeuronLines`, the slope from `α`, else CROWN's), for a sigmoid or tanh the forward pass's
line `slope t + offset` shifted down and up by its error, two parallels that no slope moves. The
next layer reads the set of `ActNet.enclose`.

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `N` – the chain
* `Z` – the input set
* `α` – the ReLUs' lower slopes per activation layer, none for CROWN's

## Output
* the chain with its boxes and lines
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ActNet.record {n k : ℕ} (N : ActNet 𝕋 n k) (Z : Zonotope (Vec 𝕋 n))
    (α : List (Array 𝕋)) : CrownNet 𝕋 n k :=
  match N with
  | .nil => .nil
  | .layer W b act rest =>
    -- the layers after this one, from its output set
    let Y := ((ActNet.layerNet W b act.relaxation).evaluateGraph Z).materialise
    -- the interval before the activation
    let I := ((ActNet.layerNet W b none).evaluateGraph Z).interval.materialise
    .linear W b <| match act, act.relaxation (𝕋 := 𝕋) with
      | .relu, _ =>
        -- CROWN's lines, at the slopes of this layer
        let lines := Vector.ofFn fun i =>
          crownNeuronLines false (α.headD #[])[i.val]? (I.inf i) (I.sup i)
        .act (fun _ => false) I.inf I.sup (fun i => (lines.get i).1) (fun i => (lines.get i).2.1)
          (fun i => (lines.get i).2.2.1) (fun i => (lines.get i).2.2.2) (rest.record Y α.tail)
      | _, none => rest.record Y α
      | _, some R =>
        -- the two parallels around the forward pass's line
        let slope := fun i => R.slope (I.inf i) (I.sup i)
        .act (fun _ => false) I.inf I.sup slope (R.box I).inf slope (R.box I).sup
          (rest.record Y α.tail)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
