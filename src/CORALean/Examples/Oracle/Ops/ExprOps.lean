import CORALean.Global.ExprEvalFloat
import CORALean.Global.ExprSubstituteExact
import CORALean.Global.ExprSystemFloat
import CORALean.ContSet.Interval.Float.Operations.ExprEncloseNonzeroFloat
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.WireScalars

/-!
# `global.expr`: CORA.cpp's symbolic expressions

`program` lists steps, each building an expression from earlier ones by CORA.cpp's constructors
(`ExprFloat.lean`): `const`, `var`, `plus`, `minus`, `times`, `rdivide`, `neg`, `pow`, `rpow`,
`fn`, `diff`. The reply: `trees` and `raised`, per step. With `points`: `values` (`evalFloat`);
with `matrix` (`exprs`, `first`, `rows`, `cols`, or a list of them): `matrices`
(`evalMatrixFloat`). With `boxes`: `ranges` (`encloseFloat`); with `nonzero` (step indices, or a
list of them): the ranges, `null` for a zero (`encloseNonzeroFloat`). With `system` the program is
followed by the steps of the system's derivatives (`ExprSystemFloat.lean`). `nearest` only.
`global.exprSubstitute` replaces the variables of expressions of such a program, at every dtype.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       17-December-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The tree as text: `(c v)`, `(x i)`, `(add a b)`, `(pow a n)`, `(rpow a p)`, `(sin a)`. -/
private def aux_tree (dops : DtypeOps 𝕋) : ExprData 𝕋 → String
  | .const v => s!"(c {(showFloatScalar dops v).compress})"
  | .var i => s!"(x {i})"
  | .add a b => s!"(add {aux_tree dops a} {aux_tree dops b})"
  | .sub a b => s!"(sub {aux_tree dops a} {aux_tree dops b})"
  | .mul a b => s!"(mul {aux_tree dops a} {aux_tree dops b})"
  | .div a b => s!"(div {aux_tree dops a} {aux_tree dops b})"
  | .neg a => s!"(neg {aux_tree dops a})"
  | .pow a n => s!"(pow {aux_tree dops a} {n})"
  | .rpow a p => s!"(rpow {aux_tree dops a} {(showFloatScalar dops p).compress})"
  | .fn f a => s!"({f.name} {aux_tree dops a})"

/-- An earlier step's expression, or the error it raised. -/
private def aux_operand (built : Array (Except String (ExprData 𝕋))) (step : Json) (name : String) :
    Except String (Except String (ExprData 𝕋)) := do
  let k ← natField step name
  if h : k < built.size then pure built[k] else throw s!"expr: step {k} is not an earlier one"

/-- An integer field. -/
private def aux_int (j : Json) (name : String) : Except String Int := do
  match (← field j name).getInt? with
  | .ok n => pure n
  | .error _ => throw s!"field `{name}` must be an integer"

/-- One step of the program: the expression, or the error CORA.cpp raises. -/
private def aux_step (dops : DtypeOps 𝕋) (built : Array (Except String (ExprData 𝕋)))
    (step : Json) : Except String (Except String (ExprData 𝕋)) := do
  let op ← strField step "op"
  -- the leaves, then the operations of one and of two operands
  if op == "const" then return .ok (.const (← readFloatScalar dops "v" (← field step "v")))
  if op == "var" then return .ok (.var (← natField step "i"))
  let x ← aux_operand built step "a"
  match op with
  | "neg" => return (do pure (ExprData.negFloat (← x)))
  | "pow" => let n ← aux_int step "n"; return (do pure ((← x).powIntFloat n))
  | "rpow" =>
    let p ← readFloatScalar dops "p" (← field step "p")
    return (do (← x).powRealFloat p)
  | "diff" => let i ← natField step "i"; return (do (← x).diffFloat i)
  | "fn" =>
    let name ← strField step "f"
    let some f := ExprFn.all.find? (·.name == name) | throw s!"expr: unknown function `{name}`"
    return (do pure (ExprData.fn f (← x)))
  | _ => pure ()
  -- the operations of two operands
  let y ← aux_operand built step "b"
  match op with
  | "plus" => return (do pure (ExprData.plusFloat (← x) (← y)))
  | "minus" => return (do pure (ExprData.minusFloat (← x) (← y)))
  | "times" => return (do pure (ExprData.timesFloat (← x) (← y)))
  | "rdivide" => return (do ExprData.rdivideFloat (← x) (← y))
  | _ => throw s!"expr: unknown step `{op}`"

/-- A result or its error for the wire: `{raised: null, key: value}` or `{raised: e}`. -/
private def aux_result (key : String) : Except String Json → Json
  | .ok v => Json.mkObj [("raised", Json.null), (key, v)]
  | .error e => Json.mkObj [("raised", Json.str e)]

/-- The ranges of the boxes for the wire. -/
private def aux_ranges (dops : DtypeOps 𝕋) (rs : Array (𝕋 × 𝕋)) : List (String × Json) :=
  [("lo", showFloatScalars dops (rs.map (·.1))), ("hi", showFloatScalars dops (rs.map (·.2)))]

/-- Per expression its ranges over the boxes, `null` for a zero; `per` is per box. -/
private def aux_nonzero (dops : DtypeOps 𝕋) (count : Nat) (per : Array (Array (Option (𝕋 × 𝕋)))) :
    Json :=
  Json.arr ((List.range count).toArray.map fun k =>
    match (per.getD 0 #[]).getD k none with
    | none => Json.null
    | some _ =>
      Json.mkObj (aux_ranges dops (per.map fun row => (row.getD k none).getD (zero, zero))))


/-- The program's steps, then those of `system`'s derivatives (`ExprSystemFloat.lean`); a
derivative that raises makes every entry raise. -/
private def aux_system (program : Array (Except String (ExprData 𝕋))) (system : Option Json) :
    Except String (Array (Except String (ExprData 𝕋))) := do
  let some sys := system | return program
  let ids ← arrField sys "f"
  let f ← ids.mapM fun j => match j.getNat? with
    | .ok k => pure (program.getD k (.error "expr: no such step"))
    | .error _ => throw "system: an index"
  let d ← natField sys "d"
  let third := (fieldOpt sys "third" >>= (·.getBool? |>.toOption)).getD false
  let r := f.size
  -- the derivatives, or the error of the first step that raises, for every entry
  let spread := fun (count : Nat) (e : Except String (Array (ExprData 𝕋))) =>
    match e with
    | .ok es => es.map Except.ok
    | .error msg => Array.replicate count (.error msg)
  let dae := (fieldOpt sys "dae" >>= (·.getBool? |>.toOption)).getD false
  -- a NonlinearSys interleaves the two; a NonlinDASys takes the Jacobian, then the Hessian
  let both := if dae then do
      let jac ← ExprData.jacobianFloat (← f.mapM id) d
      pure (jac, ← ExprData.secondDerivativesFloat jac r d)
    else do ExprData.systemDerivativesFloat (← f.mapM id) d
  let jac := spread (r * d) (both.map (·.1))
  let hess := spread (r * d * d) (both.map (·.2))
  let thirds := if third then
    spread (r * d * d * d) (do ExprData.thirdDerivativesFloat (← both).2 r d) else #[]
  return program ++ jac ++ hess ++ thirds


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `global.expr`: the program's expressions, their values and their ranges. -/
def handleExpr (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "expr" req ["program", "system", "points", "boxes", "matrix", "nonzero"]
  if dops.guaranteed || (elemOverride (𝕋 := 𝕋)).isNone then
    throw s!"expr: not served at `{dops.label}`: CORA.cpp evaluates with the machine's elementary \
      functions; use dtype `nearest`"
  -- 1. the program, step by step
  let program ← (← arrField req "program").foldlM (fun acc step => do
    pure (acc.push (← aux_step dops acc step))) #[]
  let built ← aux_system program (fieldOpt req "system")
  let trees := built.map fun r => match r with
    | .ok e => Json.str (aux_tree dops e)
    | .error _ => Json.null
  let raised := built.map fun r => match r with
    | .ok _ => Json.null
    | .error e => Json.str e
  -- 2. the points and the boxes
  let points ← ((fieldOpt req "points").getD (Json.arr #[])).getArr?.mapError (fun _ => "points")
    |>.toOption.getD #[] |>.mapM fun p => readFloatScalars dops (Json.mkObj [("p", p)]) "p"
  let boxes ← ((fieldOpt req "boxes").getD (Json.arr #[])).getArr?.toOption.getD #[] |>.mapM
    fun b => do
      let lo ← readFloatScalars dops b "lo"
      let hi ← readFloatScalars dops b "hi"
      pure ((List.range lo.size).toArray.map fun k => (lo.getD k zero, hi.getD k zero))
  -- 3. the values at the points and the ranges over the boxes
  let values := built.map fun r => aux_result "v" do
    let e ← r
    pure (showFloatScalars dops (← points.mapM e.evalFloat))
  let ranges := built.map fun r => aux_result "box" do
    let e ← r
    pure (Json.mkObj (aux_ranges dops (← boxes.mapM e.encloseFloat)))
  -- 4. a matrix of steps at each point
  let matrix := fun (m : Json) => do
      let ids ← arrField m "exprs"
      let es ← ids.mapM fun j => do
        let k ← match j.getNat? with | .ok k => pure k | .error _ => throw "matrix: an index"
        pure (built.getD k (.error "expr: no such step"))
      let (first, rows, cols) := (← natField m "first", ← natField m "rows", ← natField m "cols")
      pure (aux_result "m" do
        let es ← es.mapM id
        pure (Json.arr (← points.mapM fun x => do
          pure (showFloatScalars dops (← ExprData.evalMatrixFloat es first rows cols x)))))
  let matrices ← match fieldOpt req "matrix" with
    | none => pure Json.null
    | some (Json.arr ms) => Json.arr <$> ms.mapM matrix
    | some m => matrix m
  -- 5. the ranges of the nonzero steps over the boxes
  let nonzeroOf := fun (ids : Json) => do
      let es ← (← ids.getArr?.mapError fun _ => "nonzero: a list").mapM fun j => do
        let k ← match j.getNat? with | .ok k => pure k | .error _ => throw "nonzero: an index"
        pure (built.getD k (.error "expr: no such step"))
      pure (aux_result "ranges" do
        let es ← es.mapM id
        pure (aux_nonzero dops es.size (← boxes.mapM (ExprData.encloseNonzeroFloat es))))
  let nonzero ← match fieldOpt req "nonzero" with
    | none => pure Json.null
    | some (Json.arr lists) =>
      if lists.all (fun l => (l.getArr?).isOk) && lists.size > 0 then
        Json.arr <$> lists.mapM nonzeroOf
      else nonzeroOf (Json.arr lists)
    | some ids => nonzeroOf ids
  pure [("trees", Json.arr trees), ("raised", Json.arr raised), ("values", Json.arr values),
    ("ranges", Json.arr ranges), ("matrices", matrices), ("nonzero", nonzero)]

/-- The tree of an expression as the replies print it, for the ops that reply expressions. -/
def exprTreeText (dops : DtypeOps 𝕋) (e : ExprData 𝕋) : String := aux_tree dops e

/-- The expressions of a program's steps (`program` of `global.expr`), each or its error. -/
def exprProgram (dops : DtypeOps 𝕋) (steps : Array Json) :
    Except String (Array (Except String (ExprData 𝕋))) :=
  steps.foldlM (fun acc step => do pure (acc.push (← aux_step dops acc step))) #[]

/-- `global.exprSubstitute`: the steps `f` of `program` with the variable `i` replaced by the step
`values[i]` (`ExprData.substituteFloat`): `trees`, `raised`, and `exact` where no fold rounds and
the tree is the composition (`ExprData.eval_substituteFloat`). -/
def handleExprSubstitute (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "exprSubstitute" req ["program", "f", "values"]
  let steps ← arrField req "program"
  -- a guaranteed dtype has no value for these constants
  if dops.guaranteed && steps.any fun st => (fieldOpt st "v").any fun v =>
      v == Json.null || v == Json.str "inf" || v == Json.str "-inf" then
    throw "exprSubstitute: a constant that is not finite"
  let program ← exprProgram dops steps
  let exprs := fun (name : String) => do (← arrField req name).mapM fun j => match j.getNat? with
    | .ok k => match program.getD k (.error s!"exprSubstitute: no step {k}") with
      | .ok e => pure e
      | .error e => throw e
    | .error _ => throw s!"exprSubstitute: `{name}` lists steps"
  let values := (← exprs "values").toList
  let fs ← exprs "f"
  let out := fs.map (·.substituteFloat values)
  pure [("trees", Json.arr (out.map fun r => match r with
      | .ok e => Json.str (exprTreeText dops e)
      | .error _ => Json.null)),
    ("raised", Json.arr (out.map fun r => match r with
      | .ok _ => Json.null
      | .error e => Json.str e)),
    ("exact", Json.arr (fs.map fun f => Json.bool (f.substituteExact values)))]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
