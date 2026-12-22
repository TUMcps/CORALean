module

public import CORALean.NN.Operations.GraphSlotsErrors
public import CORALean.NN.Operations.GraphSlotsCarry
public import CORALean.NN.Operations.ReluLayerEncloseLayer
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A ReLU layer of the zonotope of a recorded chain

The step of `CrownNet.enclose` at an activation: the lines are taken at the zonotope's interval cut
by the bounds of the record, where the cut is not empty; the slopes map the zonotope, and the errors
go into generators or the error box.

## Inputs
* `n` – the neurons of the layer
* `p` – the neurons carried on as they are
* `l` – the recorded lower bounds
* `u` – the recorded upper bounds
* `s` – the neurons whose errors get a generator
* `Z` – the set before the ReLU

## Output
* the bounds of the lines, and the set after the ReLU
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

/-- The box `I` cut by the bounds `l`, `u`, neuron by neuron where that is not empty. -/
@[step_of CrownNet.encloseAct]
def CrownNet.step_cutBox {n : ℕ} (l u : Vec 𝕋 n) (I : Interval (Vec 𝕋 n)) : Interval (Vec 𝕋 n) :=
  let ok (i : Fin n) : Bool := le (maximum (I.inf i) (l i)) (minimum (I.sup i) (u i))
  ⟨fun i => if ok i && ltStrict (I.inf i) (l i) then l i else I.inf i,
    fun i => if ok i && ltStrict (u i) (I.sup i) then u i else I.sup i⟩


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.encloseAct {n : ℕ} (p : Fin n → Bool) (l u : Vec 𝕋 n) (s : GraphSlots 𝕋)
    (Z : Zonotope (Vec 𝕋 n)) : Interval (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) :=
  -- 1. the bounds, and the lines there
  let I := (CrownNet.step_cutBox l u Z.interval.materialise).materialise
  let R i := reluRelaxationUnless (p i) (reluSlope (𝕋 := 𝕋))
  let D := diagonalBlock fun i => (R i).slope (I.inf i) (I.sup i)
  let E : Interval (Vec 𝕋 _) := ⟨fun i => ((R i).box I).inf i, fun i => ((R i).box I).sup i⟩
  -- 2. the slopes, and the errors in generators or the error box
  (I, ((Zonotope.mtimes D Z).plus ((s.carry p).errors E.materialise)).materialise)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
