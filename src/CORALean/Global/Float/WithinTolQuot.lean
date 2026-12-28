module

public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# CORA.cpp's tolerance comparison of two numbers

`within_tol.cpp`, CORA's `withinTol`: the difference is within `tol` absolutely, or its quotient by
the smaller magnitude is, or the numbers are equal. The quotient is taken only for a magnitude
above zero; a float quotient by zero is infinite or not a number, which fails a finite `tol` alike.

## Inputs
* `tol` – tolerance
* `a` – first number
* `b` – second number

## Output
* whether `a` and `b` agree up to `tol`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The absolute, the relative and the exact test. -/
def withinTolQuot (tol a b : 𝕋) : Bool :=
  let absolute := fun x : 𝕋 => maximum x (neg x)
  let difference := absolute (addUp a (neg b))
  let smaller := minimum (absolute a) (absolute b)
  le difference tol || (!le smaller zero && le (divUp difference smaller) tol)
    || (le a b && le b a)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
