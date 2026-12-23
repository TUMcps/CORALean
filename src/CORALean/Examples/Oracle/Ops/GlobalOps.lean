import CORALean.Examples.Oracle.Ops.ExactTimeOps
import CORALean.Examples.Oracle.Ops.ExprOps
import CORALean.Examples.Oracle.Ops.LinprogOps
import CORALean.Examples.Oracle.Ops.TrajectoryOps

/-!
# The class `global` of the oracle

The ops of CORA.cpp's own algorithms that no CORA class has: the simplex solver (`linprog`) and
the exact time (`exactTime`, `timeSetdiff`), the symbolic expressions (`expr`, `exprSubstitute`)
and the trajectories (`trajectory`).

## Inputs
* `dops` – dtype operations
* `name` – the op's name without `global.`
* `req` – request

## Output
* the response fields, or an error message; `none` for a name this class does not serve
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       16-December-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `"global.<name>"`; `none` if not served. -/
def handleGlobalOp (dops : DtypeOps 𝕋) (name : String) (req : Json) : Option Resp :=
  match name with
  | "linprog" => some (handleLinprog dops req)
  | "exactTime" => some (handleExactTime dops req)
  | "expr" => some (handleExpr dops req)
  | "exprSubstitute" => some (handleExprSubstitute dops req)
  | "timeSetdiff" => some (handleTimeSetdiff req)
  | "trajectory" => some (handleTrajectory dops req)
  | _ => none

/-- The ops of the class `global`. -/
def globalOpNames : List String :=
  ["linprog", "exactTime", "expr", "exprSubstitute", "timeSetdiff", "trajectory"]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
