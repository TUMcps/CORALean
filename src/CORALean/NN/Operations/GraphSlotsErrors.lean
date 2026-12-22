module

public import CORALean.NN.Operations.GraphSlotsPick
public import CORALean.NN.Operations.ZonotopeOfRadii
public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope

@[expose] public section

/-!
# The errors of a layer as a zonotope

CORA.cpp's "middle and reach" of a layer's errors: a generator per neuron of the slots, the others'
radii in the error box (CORA's interval center).

## Inputs
* `slots` – the neurons whose errors get a generator
* `I` – the box of the errors

## Output
* the zonotope of the errors
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def GraphSlots.errors (slots : GraphSlots 𝕋) (I : Interval (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  match slots with
  | .all => I.zonotope
  | s =>
    let ρ := Vector.ofFn I.radiusFrom
    Zonotope.ofRadii (s.pick fun i => ρ.get i) (Vector.ofFn I.center) ρ

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
