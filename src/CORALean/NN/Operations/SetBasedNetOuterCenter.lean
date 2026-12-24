module

public import CORALean.NN.Definitions.SetBasedNetRound32
public import CORALean.NN.Operations.SetBasedNetCenterBox
public import CORALean.NN.Operations.SetBasedNetOuterBox

@[expose] public section

/-!
# The root of the search over a box

CORA.cpp's `NnProblem::outer_lo`, `outer_hi` as center and radius: the box that also holds its ends
rounded to binary32 (`SetBasedNet.outerBox`), so a bound over it is one over the box of the
property. For ends in binary32 it is that box.

## Inputs
* `round32` – the roundings to binary32
* `l` – lower end of the box
* `u` – upper end of the box

## Output
* its center and its radius
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def SetBasedNet.outerCenter (round32 : SetBasedNet.Round32 𝕋) (l u : Vec 𝕋 n) :
    Vector 𝕋 n × Vector 𝕋 n :=
  let B := outerBox round32.near l u
  centerBox (Vector.ofFn B.1) (Vector.ofFn B.2)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
