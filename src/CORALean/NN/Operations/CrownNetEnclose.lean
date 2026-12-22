module

public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Operations.ReluLayerEncloseLayer
public import CORALean.NN.Operations.GraphSlotsErrors
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The zonotope of a recorded ReLU chain at its bounds

CORA.cpp's `ZonoNet::forward` with given bounds: the forward pass of a chain whose ReLU lines are
taken at the zonotope's interval cut by the bounds of the record, where the cut is not empty.

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `F` – the recorded chain, its activations ReLUs
* `s` – the neurons whose errors get a generator, one entry per ReLU layer; all where it ends
* `Z` – the set of the inputs

## Output
* the zonotope of the outputs
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The box `I` cut by the bounds `l`, `u`, neuron by neuron where that is not empty. -/
@[step_of CrownNet.enclose]
def CrownNet.step_cutBox {n : ℕ} (l u : Vec 𝕋 n) (I : Interval (Vec 𝕋 n)) : Interval (Vec 𝕋 n) :=
  let ok (i : Fin n) : Bool := le (maximum (I.inf i) (l i)) (minimum (I.sup i) (u i))
  ⟨fun i => if ok i && ltStrict (I.inf i) (l i) then l i else I.inf i,
    fun i => if ok i && ltStrict (u i) (I.sup i) then u i else I.sup i⟩


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.enclose {n k : ℕ} (F : CrownNet 𝕋 n k) (s : List (GraphSlots 𝕋))
    (Z : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 k) :=
  match F with
  | .nil => Z
  | .linear W b rest => rest.enclose s (ReluLayer.encloseLayer ⟨_, _, W, b, false⟩ .all #[] Z)
  | .split _ rest => rest.enclose s Z
  | .act l u _ _ _ _ rest =>
    -- 1. the bounds, and the lines there
    let I := (CrownNet.step_cutBox l u Z.interval.materialise).materialise
    let R := reluRelaxation (reluSlope (𝕋 := 𝕋))
    let D := diagonalBlock fun i => R.slope (I.inf i) (I.sup i)
    -- 2. the slopes, and the errors in generators or the error box
    rest.enclose s.tail ((Zonotope.mtimes D Z).plus
      ((s.headD .all).errors (R.box I).materialise)).materialise

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
