import CORALean.ContDynamics.NonlinearSys.Operations.FalsifyTreesFloat
import CORALean.ContDynamics.NonlinearSysDT.Operations.FalsifyDynExpr
import CORALean.Examples.Oracle.Ops.NonlinearSysOps
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.StlCodec
import CORALean.Examples.Oracle.Ops.WireScalars

/-!
# Oracle ops: the certificates of falsified runs

`falsifyRun` of `nonlinearSys.` and `nonlinearSysDT.`: whether a run given by its start state and
its inputs is proved to violate a specification, the output given by its trees `g`. A linear system
is sent by the trees of its equations.

## Inputs
* none

## Output
* the handlers, by class
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- What both ops read: the sizes, the trees, the specification `H` and the start state. -/
private structure aux_Run (𝕋 : Type) where
  n : ℕ
  m : ℕ
  r : ℕ
  p : ℕ
  f : Fin n → DynExpr 𝕋
  g : Fin r → DynExpr 𝕋
  H : HalfspaceRows 𝕋
  isUnsafe : Bool
  x0 : Vec 𝕋 n

/-- The parts of a request. -/
private def aux_run (dops : DtypeOps 𝕋) (req : Json) : Except String (aux_Run 𝕋) := do
  let n ← natField req "n"
  let m ← natField req "m"
  let fs ← (← arrField req "f").mapM (parseDynExpr dops n m)
  let gs ← (← arrField req "g").mapM (parseDynExpr dops n m)
  -- the rows of the specification, over the outputs
  let H ← readHalfspaceRows dops req "H"
  if H.n ≠ gs.size then throw s!"`H` has {H.n} columns, `g` {gs.size} components"
  if h : fs.size = n then
    pure { n, m, r := gs.size, p := ← natField req "p", f := fun i => fs[i.val]'(h ▸ i.isLt),
           g := fun i => gs[i], H, isUnsafe := ← boolFieldOr req "unsafe" false,
           x0 := ← parseVecFixed dops.readExact n (← field req "x0") }
  else throw s!"`f` has {fs.size} components, expected n = {n}"

/-- The inputs `u`, one list of `m` entries per step. -/
private def aux_inputs (dops : DtypeOps 𝕋) (req : Json) (m : ℕ) :
    Except String (Array (Vec 𝕋 m)) := do
  (← arrField req "u").mapM (parseVecFixed dops.readExact m)

/-- `nonlinearSys.falsifyRun` (`NonlinearSys.falsifyTreesFloat_sound`): the steps are the lengths
`timeSteps` with one input each, and one more input that the output reads at the end. -/
private def aux_continuous (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "falsifyRun" req ["n", "m", "p", "f", "g", "H", "unsafe", "x0", "u", "timeSteps",
    "taylorTerms", "zonotopeOrder", "linearStep", "enlarge", "fuel"]
  let R ← aux_run dops req
  let us ← aux_inputs dops req R.m
  let Δts ← readFloatScalars dops req "timeSteps"
  let options : LinearSys.ReachFloatOptions 𝕋 :=
    { Δt := zero, η := ← natField req "taylorTerms", ρ := ← natField req "zonotopeOrder" }
  match us.back? with
  | none => throw "falsifyRun: `u` needs an input for the output"
  | some last =>
    if us.size ≠ Δts.size + 1 then throw "falsifyRun: `u` needs one input more than `timeSteps`"
    let enlarge ← scalarOrDefault dops req "enlarge" 2476979795053773 (-51)
    valueBool (NonlinearSys.falsifyTreesFloat R.p R.f R.g options enlarge
      (← natOrDefault req "fuel" 100) (← parseLinearStep req) R.H R.isUnsafe R.x0
      (Δts.zip us).toList last)

/-- `nonlinearSysDT.falsifyRun` (`NonlinearSysDT.falsifyDynExpr_sound`) at the step of the last of
the inputs. -/
private def aux_discrete (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "falsifyRun" req ["n", "m", "p", "f", "g", "H", "unsafe", "x0", "u"]
  let R ← aux_run dops req
  let us ← aux_inputs dops req R.m
  if us.isEmpty then throw "falsifyRun: `u` needs an input for the output"
  valueBool (NonlinearSysDT.falsifyDynExpr R.p R.f R.g R.H R.isUnsafe R.x0
    (fun k => us.getD k fun _ => zero) (us.size - 1))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The ops of this file. -/
def falsifyRunOpNames : List String := ["nonlinearSys.falsifyRun", "nonlinearSysDT.falsifyRun"]

/-- `"<cls>.<op>"`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleFalsifyRunOp (dops : DtypeOps 𝕋) (cls op : String) (req : Json) : Option Resp :=
  match cls, op with
  | "nonlinearSys", "falsifyRun" => some (aux_continuous dops req)
  | "nonlinearSysDT", "falsifyRun" => some (aux_discrete dops req)
  | _, _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
