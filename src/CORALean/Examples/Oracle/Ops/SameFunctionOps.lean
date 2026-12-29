import CORALean.ContDynamics.NonlinearSys.Operations.DynExprSameFunction
import CORALean.Examples.Oracle.Ops.LevelSetOps
import CORALean.Examples.Oracle.Ops.NonlinearSysOps
import CORALean.HybridDynamics.Operations.LevelSetIsequalTrees

/-!
# Oracle ops: functions that are certainly the same

`isequalExact` of `nonlinearSys.` and `nonlinearReset.`, component by component, and `isequalExact`
and `compactExact` of `levelSet.`; the functions are trees as in `nonlinearSys`.

## Inputs
* none

## Output
* the handlers, by class
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The constraints of the request: the trees in `f`, their comparisons in `ops`. -/
private def aux_constraints (dops : DtypeOps 𝕋) (req : Json) (n : ℕ) (f ops : String) :
    Except String (List (DynExpr 𝕋 × CORALean.Real.CompOp)) := do
  let fs ← (← arrField req f).mapM (parseDynExpr dops n 0)
  let cs ← (← arrField req ops).mapM fun op => parseCompOp (Json.mkObj [("op", op)])
  if fs.size ≠ cs.size then throw s!"`{f}` and `{ops}` need the same length"
  pure (fs.zip cs).toList

/-- `isequalExact` of two lists of functions of `n` states and `m` inputs: `value` is `true` if
they are pairwise the same up to the tolerance `tol`, none without it
(`DynExpr.sameFunction_within`, `DynExpr.sameFunction_eval` without a tolerance). -/
private def aux_functions (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "isequalExact" req ["n", "m", "f", "g", "tol"]
  let n ← natField req "n"
  let m ← natField req "m"
  let tol ← match fieldOpt req "tol" with
    | some t => readFloatScalar dops "tol" t
    | none => pure zero
  let f ← (← arrField req "f").mapM (parseDynExpr dops n m)
  let g ← (← arrField req "g").mapM (parseDynExpr dops n m)
  valueBool (f.size == g.size && (f.zip g).all fun (a, b) => a.sameFunction n m (ToRat.toRat tol) b)

/-- `levelSet.isequalExact` (`LevelSet.isequalTrees_exact`). -/
private def aux_isequal (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "isequalExact" req ["n", "f", "ops", "g", "ops2"]
  let n ← natField req "n"
  valueBool (LevelSet.isequalTrees n (← aux_constraints dops req n "f" "ops")
    (← aux_constraints dops req n "g" "ops2"))

/-- `levelSet.compactExact` (`LevelSet.compactTrees_exact`): the comparisons `ops` of the first
constraints that are left, or `empty` for `1 ≤ 0`. -/
private def aux_compact (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "compactExact" req ["n", "f", "ops"]
  let n ← natField req "n"
  let left := LevelSet.compactTrees n (← aux_constraints dops req n "f" "ops")
  let empty := match left with
    | [(.one, .le)] => true
    | _ => false
  pure [("empty", Json.bool empty), ("ops", Json.arr (left.map fun c => Json.str (match c.2 with
    | .le => "le"
    | .lt => "lt"
    | .eq => "eq")).toArray)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The ops of this file. -/
def sameFunctionOpNames : List String :=
  ["levelSet.compactExact", "levelSet.isequalExact", "nonlinearReset.isequalExact",
    "nonlinearSys.isequalExact"]

/-- `"<cls>.<op>"`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleSameFunctionOp (dops : DtypeOps 𝕋) (cls op : String) (req : Json) : Option Resp :=
  match cls, op with
  | "levelSet", "compactExact" => some (aux_compact dops req)
  | "levelSet", "isequalExact" => some (aux_isequal dops req)
  | "nonlinearReset", "isequalExact" => some (aux_functions dops req)
  | "nonlinearSys", "isequalExact" => some (aux_functions dops req)
  | _, _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
