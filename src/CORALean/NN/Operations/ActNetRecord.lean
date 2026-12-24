module

public import CORALean.NN.Operations.ActKindRelaxation
public import CORALean.NN.Operations.ActNetLayerNet
public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Layers.Operations.RelaxationBox

@[expose] public section

/-!
# The record of the forward pass of a chain with an activation per layer, for CROWN's bound

The chain as a `CrownNet` with the lines of CORA.cpp's `ZonoNet::forward`: a linear layer per
`W x + b`, then per activation the interval of the set there and the line `slope t + offset` shifted
down and up by its error, so two parallel lines. The next layer reads the set of
`ActNet.enclose`.

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `N` – the chain
* `Z` – the input set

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

def ActNet.record {n k : ℕ} (N : ActNet 𝕋 n k) (Z : Zonotope (Vec 𝕋 n)) : CrownNet 𝕋 n k :=
  match N with
  | .nil => .nil
  | .layer W b act rest =>
    -- the layers after this one, from its output set
    let next := rest.record ((ActNet.layerNet W b act.relaxation).evaluateGraph Z).materialise
    .linear W b <| match act.relaxation (𝕋 := 𝕋) with
      | none => next
      | some R =>
        -- the interval before the activation and the lines there
        let I := ((ActNet.layerNet W b none).evaluateGraph Z).interval.materialise
        let slope := fun i => R.slope (I.inf i) (I.sup i)
        .act (fun _ => false) I.inf I.sup slope (R.box I).inf slope (R.box I).sup next

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
