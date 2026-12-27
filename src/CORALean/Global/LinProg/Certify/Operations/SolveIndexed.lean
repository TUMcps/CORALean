module

public import CORALean.Global.LinProg.Certify.Operations.Basic
public import CORALean.Global.LinProg.Certify.Operations.OfHalfspaces
public import CORALean.Global.LinProg.LinprogFloat

@[expose] public section

/-!
# A program over named variables, solved

`solve` hands the program to CORA.cpp's solver (`linprogFloat`), a missing bound an infinity: the
value is a suggestion. `IndexedProgram.certify` checks it.

## Inputs
* `P` – program over the variables `ι`

## Output
* the solver's answer; an error the solver raises
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

namespace IndexedProgram

variable {𝕋 ι : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The answer of CORA.cpp's solver. -/
def solve (P : IndexedProgram 𝕋 ι) : Except String (LinProgResult 𝕋) := do
  let H := P.rows
  let inf : 𝕋 := divUp one zero
  -- the rows without the bounds, then the bounds with infinities
  let lp : LinProg 𝕋 :=
    { LinProg.ofHalfspaces H #[] #[] with
      lb := P.inOrder fun i => (P.lower i).getD (neg inf)
      ub := P.inOrder fun i => (P.upper i).getD inf }
  match ← linprogFloat lp [P.inOrder P.cost] with
  | [r] => pure r
  | _ => throw "linprog: one cost has one answer"

end IndexedProgram

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
