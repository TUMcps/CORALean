module

public import CORALean.Global.LinProg.Certify.Operations.CertifyExact

@[expose] public section

/-!
# A scalar below a rational number

`q` rounded down once, as the bounds of the certified programs are: the certificate of the cost `q`
over the program of one variable that is fixed at zero.

## Inputs
* `q` – rational number

## Output
* a scalar at most `q`, none if no candidate is
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def LinProg.ratBelow (q : ℚ) : Option 𝕋 :=
  match LinProg.certifyExact (𝕋 := 𝕋)
      { n := 1, f := #[], Aineq := #[], bineq := #[], Aeq := #[], beq := #[], lb := #[zero],
        ub := #[zero] } [(#[], fun _ => 0, q)] with
  | .ok [p] => p.2.lower
  | _ => none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
