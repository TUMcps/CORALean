module

public import CORALean.Global.Float.FloatOps
public import CORALean.NN.Definitions.SetBasedNetRound32

@[expose] public section

/-!
# The box in which counterexamples are searched

CORA.cpp's `NnProblem::lo`, `hi`: the binary32 numbers of the box of the property, so that a
candidate stays in it when it is rounded to binary32. Where a coordinate holds none, both ends are
rounded to nearest, and the check of the candidate decides.

## Inputs
* `round32` – the roundings to binary32
* `l` – lower end of the box
* `u` – upper end of the box

## Output
* the ends of the box, stored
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

def SetBasedNet.innerBox (round32 : SetBasedNet.Round32 𝕋) (l u : Vec 𝕋 n) :
    Vector 𝕋 n × Vector 𝕋 n :=
  let a := Vector.ofFn fun j => round32.up (l j)
  let b := Vector.ofFn fun j => round32.down (u j)
  (Vector.ofFn fun j => if le (a.get j) (b.get j) then a.get j else round32.near (l j),
    Vector.ofFn fun j => if le (a.get j) (b.get j) then b.get j else round32.near (u j))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
