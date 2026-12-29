module

public import CORALean.DiscrDynamics.Road.Operations.VehicleBodyFloat
public import CORALean.Global.StepOf
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# The deviation probabilities of a lane change

CORA.cpp's `deviation_probability` of a road with a lane change: each of the 11 states of the change
is the deviation of constant driving moved by its offset onto the 16 cells of the two lanes, the
states are weighted by their probabilities, and the result is spread over the body of a vehicle.

## Inputs
* `std` – dividers of the 8 cells of constant driving
* `field` – dividers of the 16 cells of both lanes
* `body` – dividers of the 14 displayed cells
* `lc` – probability of every state of the change

## Output
* the 16 probabilities and the 14 displayed ones
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The deviation of constant driving, the weights of its 8 cells. -/
@[step_of Road.deviationProbabilityFloat]
def Road.step_standardDeviationFloat : Fin 8 → 𝕋 :=
  -- the small numbers are exact sums of ones
  let two : 𝕋 := addUp one one
  let six := addUp (addUp two two) two
  let sixth := divUp one six
  let third := divUp two six
  ![zero, zero, sixth, third, third, sixth, zero, zero]

/-- The offset of each of the 11 states from the old lane: braking to the middle, then on. -/
@[step_of Road.deviationProbabilityFloat]
def Road.step_offsetsFloat : Fin 11 → 𝕋 :=
  let half : 𝕋 := FloatOps.half one
  -- the numbers of the lane change, exact sums of ones and halves
  let two : 𝕋 := addUp one one
  let four := addUp two two
  let period := addUp two half
  let nat := fun j : ℕ => (List.range j).foldl (fun s _ => addUp s one) zero
  let a := divUp four (mulUp period period)
  -- half the acceleration times the square of the time j/2
  let square := fun j : 𝕋 => mulUp (mulUp (mulUp half a) (mulUp j half)) (mulUp j half)
  let first := fun j : ℕ => addUp (square (nat j)) (neg two)
  let second := fun j : ℕ =>
    addUp (mulUp (divUp four period) (mulUp (nat j) half)) (neg (square (nat j)))
  fun i => if i.val < 5 then first i.val else second (i.val - 5)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The weighted states and their spread over a body of length `2`. -/
def Road.deviationProbabilityFloat (std : Fin 9 → 𝕋) (field : Fin 17 → 𝕋)
    (body : Fin 15 → 𝕋) (lc : Fin 11 → 𝕋) : (Fin 16 → 𝕋) × (Fin 14 → 𝕋) :=
  -- the states: constant driving moved by the offset, onto the cells of both lanes
  let state := fun i : Fin 11 => Road.vehicleBodyFloat
    (fun k => addUp (std k) (Road.step_offsetsFloat i)) field zero Road.step_standardDeviationFloat
  -- weighted by the probabilities of the states
  let raw : Fin 16 → 𝕋 := fun k =>
    (List.finRange 11).foldl (fun q i => addUp q (mulUp (lc i) (state i k))) zero
  -- and spread over the body
  (raw, Road.vehicleBodyFloat field body (addUp one one) raw)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
