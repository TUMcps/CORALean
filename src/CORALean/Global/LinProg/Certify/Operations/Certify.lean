module

public import CORALean.Global.LinProg.Certify.Operations.CertifyExact

@[expose] public section

/-!
# The solver's answer checked, for the costs of a program

`certifyExact` at costs stored in the scalar: the solver gets each cost as it is, the check reads it
exactly, without offset.

## Inputs
* `lp` – the program
* `costs` – the costs, `n` entries or none each

## Output
* each cost with its certificate, or the error the solver raises
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `linprogFloat` on the costs, each answer checked: the costs with their certificates, or the
error the solver raises. -/
def certify (lp : LinProg 𝕋) (costs : List (Array 𝕋)) :
    Except String (List (Array 𝕋 × LinProgCertificate 𝕋)) := do
  -- the costs read exactly, no offset
  let qs ← lp.certifyExact (costs.map fun c => (c, (fun j => ToRat.toRat (c.getD j zero)), 0))
  pure (qs.map fun p => (p.1.1, p.2))

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
