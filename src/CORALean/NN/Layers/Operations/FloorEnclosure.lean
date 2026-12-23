module

public import CORALean.NN.Layers.Definitions.Enclosure
public import CORALean.Global.Float.RatUp

@[expose] public section

/-!
# The floor enclosure

The floor of a stored value, decided in ℚ (`ToRat`). An integer is its own floor. Else the integer
below is stored where the format has it exactly, which a binary format always does: a value that is
no integer has fewer digits before the point than it stores. A format without it takes `[a - 1, a]`.
At round to nearest both ends are the machine's `floor`.

## Inputs
* none

## Output
* enclosure of the floor of a stored value
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The integer `z` as a scalar; `floorEnclosure` checks that it is exact. -/
@[step_of floorEnclosure]
def step_floorInt (z : ℤ) : 𝕋 :=
  if 0 ≤ z then ratUp (z.toNat : ℚ) else neg (ratUp ((-z).toNat : ℚ))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Both ends of the floor of a stored value. -/
def floorEnclosure : Enclosure 𝕋 where
  enclose a :=
    let q := ToRat.toRat a
    if (⌊q⌋ : ℚ) = q then ⟨a, a⟩ else
    let c : 𝕋 := step_floorInt ⌊q⌋
    if ToRat.toRat c = ⌊q⌋ then ⟨c, c⟩ else ⟨subDown a one, a⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
