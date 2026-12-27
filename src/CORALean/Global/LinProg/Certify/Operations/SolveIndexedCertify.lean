module

public import CORALean.Global.LinProg.Certify.Operations.Certify
public import CORALean.Global.LinProg.Certify.Operations.SolveIndexed

@[expose] public section

/-!
# A program over named variables, checked

`certify` keeps of the solver's answer what an exact check proves, the bounds of the variables as
rows, since a scalar with a guarantee has no infinity (`IndexedProgram.certify_encloses`).

## Inputs
* `P` – program over the variables `ι`

## Output
* the checked bounds of the program's value; an error the solver raises
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

namespace IndexedProgram

variable {𝕋 ι : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The answer of the solver, checked. -/
def certify [SoundFloatArithmetic 𝕋] [ToRat 𝕋] (P : IndexedProgram 𝕋 ι) :
    Except String (LinProgCertificate 𝕋) := do
  let lp := LinProg.ofHalfspaces P.rows (P.inOrder P.lower) (P.inOrder P.upper)
  match ← lp.certify [P.inOrder P.cost] with
  | [q] => pure q.2
  | _ => throw "linprog: one cost has one answer"

end IndexedProgram

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
