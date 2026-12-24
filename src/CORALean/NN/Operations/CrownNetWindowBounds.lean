module

public import CORALean.NN.Operations.CrownNetAlphaBound
public import CORALean.NN.Operations.CrownNetWindow

@[expose] public section

/-!
# CROWN's bounds of neurons on their window

CORA.cpp's `aux_window_bounds` (`relu_bab_crown_windows`): the backward pass of the unit rows of
every slot, both signs, at the best slopes of an ascent, through the chain restricted to the slots.
The bounds are those of the whole chain at round to nearest where no slot is read twice, and hold
of the neuron that the slot names (`CrownNet.windowBounds_holds`).

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `F` – the chain up to the neurons
* `x` – the box's center
* `r` – the box's radius
* `o` – Adam's numbers
* `steps` – the steps of the ascent
* `step` – Adam's step
* `I` – slots of the inputs
* `O` – slots of the outputs of every linear layer

## Output
* per slot of the outputs its neuron and the bounds, `none` if an input read is missing
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The unit row of a slot, times `a`. -/
@[step_of CrownNet.windowBounds]
def CrownNet.step_slotRow (a : 𝕋) {n : ℕ} (i : Fin n) : Vec 𝕋 n := fun j => if j = i then a else
    zero


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.windowBounds {n k : ℕ} (F : CrownNet 𝕋 n k) (x r : Vec 𝕋 n)
    (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) (I : Array (Option ℕ))
    (O : List (Array (Option ℕ))) : Option (List (Option ℕ × 𝕋 × 𝕋)) :=
  -- the net of the window and its box
  (F.window I O).map fun ⟨K, G⟩ =>
    let x' := gatherSlots zero I x
    let r' := gatherSlots zero I r
    -- the unit rows of every slot, both signs
    (List.finRange K.size).map fun s =>
      (K[s], G.alphaBound (step_slotRow one s) x' r' o steps step,
        neg (G.alphaBound (step_slotRow (neg one) s) x' r' o steps step))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
