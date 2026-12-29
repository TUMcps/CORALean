import CORALean.Global.ExprAffineFloat
import CORALean.Global.SpaceExConditionFloat
import CORALean.Global.SpaceExProduct
import CORALean.Examples.Oracle.Ops.ExprOps

/-!
# The steps of the SpaceEx converter

`global.exprAffine`: the matrices `f = A x + B u + c` of expressions `f` of `program`, `x` the
variables `states` and `u` the variables `inputs` (`ExprData.affineFloat_eval`); `affine` is false
if one is not affine. `global.spaceexCondition`: the conditions of the relations
(`SpaceEx.conditionFloat_holds`). `global.spaceexRegion`: the polytope of the conditions over
`vars` (`SpaceEx.polytopeFloat_mem`), or else their level set over the states, `variables` the
number of variables (`SpaceEx.levelSetFloat_mem`). `global.spaceexInitial`: the interval of the
variables `wanted` (`SpaceEx.initialSetFloat_mem`). `global.spaceexProduct`: the location of the
product of two automata for each pair of locations (`SpaceEx.productModes_runs`). `nearest` only.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The machine's elementary function; `atanh` is left out. -/
private def aux_elem (f : ExprFn) (a : 𝕋) : Except String 𝕋 := do
  let some e := (elemOverride : Option (ElemOverride 𝕋))
    | throw "unsupported: the scalar has no machine elementary functions"
  match f with
  | .sin => pure (e.sin a) | .cos => pure (e.cos a) | .tan => pure (e.tan a)
  | .exp => pure (e.exp a) | .log => pure (e.log a)
  | .asin => pure (e.asin a) | .acos => pure (e.acos a) | .atan => pure (e.atan a)
  | .sinh => pure (e.sinh a) | .cosh => pure (e.cosh a) | .tanh => pure (e.tanh a)
  | .asinh => pure (e.asinh a) | .acosh => pure (e.acosh a)
  | .atanh => throw "unsupported: atanh (std::atanh)"

/-- The program of a request. -/
private def aux_program (dops : DtypeOps 𝕋) (op : String) (req : Json) :
    Except String (Array (Except String (ExprData 𝕋))) := do
  if dops.guaranteed || (elemOverride (𝕋 := 𝕋)).isNone then
    throw s!"{op}: not served at `{dops.label}`; use dtype `nearest`"
  exprProgram dops (← arrField req "program")

/-- The expression of a step, or the error it raised. -/
private def aux_step (program : Array (Except String (ExprData 𝕋))) (j : Json) :
    Except String (ExprData 𝕋) := do
  match j.getNat? with
  | .ok k => program.getD k (.error s!"spaceex: no step {k}")
  | .error _ => throw "spaceex: a step is an index"

/-- A list of naturals. -/
private def aux_nats (j : Json) (name : String) : Except String (List ℕ) := do
  (← arrField j name).toList.mapM fun v => match v.getNat? with
    | .ok k => pure k
    | .error _ => throw s!"spaceex: `{name}` lists naturals"

/-- A relation `{cmp, lhs, rhs}` as its condition. -/
private def aux_condition (program : Array (Except String (ExprData 𝕋))) (j : Json) :
    Except String (SpaceEx.Condition 𝕋) := do
  let cmp ← match ← strField j "cmp" with
    | "le" => pure SpaceEx.Compare.le
    | "lt" => pure .lt
    | "ge" => pure .ge
    | "gt" => pure .gt
    | "eq" => pure .eq
    | "always" => pure .always
    | "never" => pure .never
    | c => throw s!"spaceex: unknown comparison `{c}`"
  let lhs ← aux_step program (← field j "lhs")
  let rhs ← aux_step program (← field j "rhs")
  pure (SpaceEx.conditionFloat cmp lhs rhs)

/-- The conditions of the field `name`. -/
private def aux_conditions (program : Array (Except String (ExprData 𝕋))) (j : Json)
    (name : String) : Except String (List (SpaceEx.Condition 𝕋)) := do
  (← arrField j name).toList.mapM (aux_condition program)

/-- A condition for the wire. -/
private def aux_printCondition (dops : DtypeOps 𝕋) (c : SpaceEx.Condition 𝕋) : Json :=
  Json.mkObj [("f", Json.str (exprTreeText dops c.f)), ("equality", Json.bool c.equality),
    ("strict", Json.bool c.strict)]

/-- Scalars for the wire. -/
private def aux_row (dops : DtypeOps 𝕋) (l : List 𝕋) : Json := showFloatScalars dops l.toArray


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `global.exprAffine`. -/
def handleSpaceExAffine (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "exprAffine" req ["program", "f", "states", "inputs"]
  let program ← aux_program dops "exprAffine" req
  let fs ← (← arrField req "f").toList.mapM (aux_step program)
  let states ← aux_nats req "states"
  let inputs ← aux_nats req "inputs"
  let splits ← fs.mapM (·.affineFloat aux_elem)
  let some splits := splits.mapM id | return [("affine", Json.bool false)]
  unless splits.all fun s => s.1.all fun p => states.contains p.1 || inputs.contains p.1 do
    throw "wrong_value: a variable that is no state and no input"
  let rows := fun (vars : List ℕ) => Json.arr
    (splits.map fun s => aux_row dops (vars.map fun v => (s.1.lookup v).getD zero)).toArray
  pure [("affine", Json.bool true), ("A", rows states), ("B", rows inputs),
    ("c", aux_row dops (splits.map (·.2)))]

/-- `global.spaceexCondition`. -/
def handleSpaceExCondition (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "spaceexCondition" req ["program", "relations"]
  let program ← aux_program dops "spaceexCondition" req
  let conds ← aux_conditions program req "relations"
  pure [("conditions", Json.arr (conds.map (aux_printCondition dops)).toArray)]

/-- `global.spaceexRegion`. -/
def handleSpaceExRegion (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "spaceexRegion" req ["program", "relations", "vars", "variables"]
  let program ← aux_program dops "spaceexRegion" req
  let conds ← aux_conditions program req "relations"
  let vars ← aux_nats req "vars"
  match ← SpaceEx.polytopeFloat aux_elem vars conds false [] with
  | some (empty, rows) =>
    pure [("polytope", Json.bool true), ("empty", Json.bool empty),
      ("A", Json.arr (rows.map fun r => aux_row dops r.a).toArray),
      ("b", aux_row dops (rows.map (·.b))),
      ("equality", Json.arr (rows.map fun r => Json.bool r.equality).toArray)]
  | none =>
    let m ← natField req "variables"
    let values := (List.range m).map fun v => (ExprData.var ((vars.idxOf? v).getD 0) : ExprData 𝕋)
    let out ← SpaceEx.levelSetFloat values conds []
    pure [("polytope", Json.bool false),
      ("f", Json.arr (out.map fun e => Json.str (exprTreeText dops e.1)).toArray),
      ("equality", Json.arr (out.map fun e => Json.bool e.2).toArray)]

/-- `global.spaceexInitial`. -/
def handleSpaceExInitial (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "spaceexInitial" req ["program", "relations", "wanted"]
  let program ← aux_program dops "spaceexInitial" req
  let conds ← aux_conditions program req "relations"
  let box ← SpaceEx.initialSetFloat aux_elem conds (← aux_nats req "wanted")
  let bound := fun (b : Option 𝕋) => (b.map (showFloatScalar dops)).getD Json.null
  pure [("lo", Json.arr (box.map fun b => bound b.1).toArray),
    ("hi", Json.arr (box.map fun b => bound b.2).toArray)]

/-- A list of assignments `[variable, step]`. -/
private def aux_assignments (program : Array (Except String (ExprData 𝕋))) (j : Json)
    (name : String) : Except String (List (ℕ × ExprData 𝕋)) := do
  (← arrField j name).toList.mapM fun a => do
    let v ← natField a "var"
    pure (v, ← aux_step program (← field a "value"))

/-- A location `{flow, invariant, jumps}`. -/
private def aux_mode (program : Array (Except String (ExprData 𝕋))) (j : Json) :
    Except String (SpaceEx.Mode 𝕋) := do
  let jumps ← (← arrField j "jumps").toList.mapM fun x => do
    pure (⟨← natField x "target", ← strField x "label", ← aux_conditions program x "guard",
      ← aux_assignments program x "reset"⟩ : SpaceEx.Jump 𝕋)
  pure ⟨← aux_assignments program j "flow", ← aux_conditions program j "invariant", jumps⟩

/-- A location of the product for the wire. -/
private def aux_printMode (dops : DtypeOps 𝕋) (m : SpaceEx.Mode 𝕋) : Json :=
  let assigned := fun (l : List (ℕ × ExprData 𝕋)) => Json.arr (l.map fun p =>
    Json.mkObj [("var", Lean.toJson p.1), ("value", Json.str (exprTreeText dops p.2))]).toArray
  let conds := fun (l : List (SpaceEx.Condition 𝕋)) =>
    Json.arr (l.map (aux_printCondition dops)).toArray
  Json.mkObj [("flow", assigned m.flow), ("invariant", conds m.invariant),
    ("jumps", Json.arr (m.jumps.map fun x => Json.mkObj [("target", Lean.toJson x.target),
      ("label", Json.str x.label), ("guard", conds x.guard),
      ("reset", assigned x.reset)]).toArray)]

/-- `global.spaceexProduct`. -/
def handleSpaceExProduct (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "spaceexProduct" req ["program", "a", "b"]
  let program ← aux_program dops "spaceexProduct" req
  let a ← (← arrField req "a").toList.mapM (aux_mode program)
  let b ← (← arrField req "b").toList.mapM (aux_mode program)
  let out ← SpaceEx.productModes a b
  pure [("modes", Json.arr (out.flatten.map (aux_printMode dops)).toArray)]


end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
