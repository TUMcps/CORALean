module

public import CORALean.ContSet.Zonotope.Float.Operations.IsCentered

@[expose] public section

/-!
# An input set around 0 and its center in the constant input

CORA.cpp's `priv_center_input`: the center `c` of `Z` joins the constant input as `u + c`, rounded,
and `Z` keeps its generators around `0`; a set around `0` stays, with its `u`. The error box takes
what the rounding of `u + c` leaves, zero at nearest, so that every sum of a point of the set and
the constant input is one afterwards (`Zonotope.moveCenter_outer`).

## Inputs
* `Z` – the set
* `u` – constant input, `none` for zero

## Output
* the set around `0` and the constant input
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

def Zonotope.moveCenter (Z : Zonotope (Vec 𝕋 n)) (u : Option (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 n) × Option (Vec 𝕋 n) :=
  if (List.finRange n).all fun i => le (Z.c i) zero && le zero (Z.c i) then (Z, u) else
    let u := u.getD fun _ => zero
    -- the constant input, stored, and what its rounding leaves
    let v := Vector.ofFn fun i => addUp (u i) (Z.c i)
    ({ Z with
        c := fun _ => zero
        I_error := ⟨fun i => addDown (Z.I_error.inf i) (subDown (addDown (u i) (Z.c i)) (v.get i)),
          fun i => addUp (Z.I_error.sup i) (subUp (addUp (u i) (Z.c i)) (v.get i))⟩ },
      some v.get)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
