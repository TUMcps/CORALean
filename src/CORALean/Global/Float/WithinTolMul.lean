module

public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# CORA.cpp's tolerance comparison of two host numbers

`cora::within_tol` of two doubles: equal, else not infinite and the difference at most `tol` or at
most `tol` times the smaller magnitude. The relative test multiplies where `withinTolQuot`, the
comparison of tensors, divides. In exact arithmetic it is MATLAB's `withinTol`.

## Inputs
* `tol` – tolerance
* `a` – first number
* `b` – second number

## Output
* whether `a` and `b` agree up to `tol`
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Equal, or both finite and within `tol` absolutely or relative to the smaller magnitude. -/
def withinTolMul (tol a b : 𝕋) : Bool :=
  let abs := fun x : 𝕋 => if le zero x then x else neg x
  let inf : 𝕋 := divUp one zero
  if le a b && le b a then true
  else if le inf (abs a) || le inf (abs b) then false
  else
    -- the difference, and the smaller magnitude
    let d := abs (addUp a (neg b))
    let m := if ltStrict (abs b) (abs a) then abs b else abs a
    le d tol || le d (mulUp tol m)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
