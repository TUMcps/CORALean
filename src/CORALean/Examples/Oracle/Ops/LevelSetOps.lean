import CORALean.ContSet.LevelSet.Float.Operations.Complement
import CORALean.ContSet.LevelSet.Float.Operations.IntersectFloat
import CORALean.ContSet.LevelSet.Float.Operations.Lift
import CORALean.ContSet.LevelSet.Float.Operations.SplitEquality
import CORALean.HybridDynamics.Operations.LevelSetContainsBoxFloat
import CORALean.HybridDynamics.Operations.LevelSetIntersectSound
import CORALean.HybridDynamics.Operations.LevelSetIsIntersectingBoxFloat
import CORALean.HybridDynamics.Operations.LevelSetTightenDomain
import CORALean.Examples.Oracle.Ops.ExprOps
import CORALean.Examples.Oracle.Ops.NonlinearSysOps
import CORALean.ContSet.PolyZonotope.Float.Operations.Construct
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.PolyZonotopeCodec
import CORALean.Examples.Oracle.Ops.PolyZonotopeHash

/-!
# `levelSet.`: CORA.cpp's level set operations

`intersect` (`intersectFloat`, `nearest` only): the function's values given, `n`, `point`, `c0`,
`gens`, `g`, `tol`, `lo`, `hi`, `f`, `grad`, `hess`, `third_lo`, `third_hi`. `intersectSound` and
`tightenDomain` (`intersectSoundFloat`, `tightenDomainFloat`, every dtype): `f` or `constraints`
as trees without inputs, with `S`, `tol` or `lo`, `hi`, tunings `p`, `k`, `steps`. The reply is
`empty`, `box` (then `lo`, `hi`) or the set. `decideBox`: the values, containment and intersection
of a box. `complement`, `splitEquality`, `lift`: trees with stored constants (the README has every
field).

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       16-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A matrix of the request with `c` columns, as its rows. -/
private def aux_rows (dops : DtypeOps 𝕋) (req : Json) (name : String) (c : Nat) :
    Except String (List (Vec 𝕋 c)) := do
  let d ← parseMatDyn dops.readExact (← field req name)
  if d.r ≠ 0 ∧ d.c ≠ c then throw s!"levelSet.intersect: `{name}` has {d.c} columns, not {c}"
  pure (List.ofFn fun i : Fin d.r => fun j : Fin c =>
    if h : j.val < d.c then d.M i ⟨j.val, h⟩ else zero)

/-- A scalar of the request. -/
private def aux_scalar (dops : DtypeOps 𝕋) (req : Json) (name : String) : Except String 𝕋 := do
  dops.readExact name (← scalarField req name)

/-- A list of vectors for the wire, a row each. -/
private def aux_printRows (dops : DtypeOps 𝕋) {n h : Nat} (G : Fin h → Vec 𝕋 n) : Json :=
  printMat dops.showExact (r := h) (c := n) fun i j => G i j


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `levelSet.intersect`: `LevelSet.intersectFloat`. -/
def handleLevelSetIntersect (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  dops.requireUnguaranteed "levelSet.intersect"
  checkFields "intersect" req ["n", "point", "c0", "gens", "g", "tol", "lo", "hi", "f", "grad",
    "hess", "third_lo", "third_hi"]
  -- the set: its point and its generators
  let n ← natField req "n"
  let point ← match (← field req "point").getBool? with
    | .ok b => pure b
    | .error _ => throw "levelSet.intersect: `point` must be a boolean"
  let c0 ← parseVecFixed dops.readExact n (← field req "c0")
  let gens ← aux_rows dops req "gens" n
  -- the box and the derivatives at its center
  let box ← match fieldOpt req "lo", fieldOpt req "hi" with
    | some l, some u => pure (some (← parseVecFixed dops.readExact n l,
        ← parseVecFixed dops.readExact n u))
    | _, _ => pure none
  let grad ← parseVecFixed dops.readExact n (← field req "grad")
  let hess ← aux_rows dops req "hess" n
  let tLo ← aux_rows dops req "third_lo" n
  let tHi ← aux_rows dops req "third_hi" n
  let zeroV : Vec 𝕋 n := fun _ => zero
  let third (k a b : Fin n) : 𝕋 × 𝕋 :=
    ((tLo.getD (k.val * n + a.val) zeroV) b, (tHi.getD (k.val * n + a.val) zeroV) b)
  let R := LevelSet.intersectFloat point c0 gens (← aux_scalar dops req "g")
    (← aux_scalar dops req "tol") box (← aux_scalar dops req "f") grad
    (fun i j => (hess.getD i.val zeroV) j) third
  -- the result: empty, the box or the set
  match R with
  | none => pure [("empty", Json.bool true), ("box", Json.bool false)]
  | some (.inl (l, u)) =>
    pure [("empty", Json.bool false), ("box", Json.bool true), ("lo", printVec dops.showExact l),
      ("hi", printVec dops.showExact u)]
  | some (.inr P₀) =>
    -- CORA.cpp's constructor: zero generators dropped, equal exponents added
    let P := PolyZonotope.nonzeroIndepGens (P₀.construct (hashedColumnOrder #[]))
    pure [("empty", Json.bool false), ("box", Json.bool false), ("c", printVec dops.showExact P.c),
      ("G", aux_printRows dops P.G), ("GI", aux_printRows dops P.GI),
      ("E", Json.arr (Array.ofFn fun l : Fin P.h =>
        Json.arr (Array.ofFn fun k : Fin P.p => Lean.toJson (P.E k l))))]

/-- The tunings `p`, `k` of the elementary functions and the bisection `steps` of the roots. -/
private def aux_tuning (req : Json) : Except String (Nat × Nat × Nat) := do
  let p ← natOrDefault req "p" 20
  let k ← natOrDefault req "k" 8
  let steps ← natOrDefault req "steps" 60
  pure (p, k, steps)

/-- `levelSet.tightenDomain`: `LevelSet.tightenDomainFloat`. -/
def handleLevelSetTighten (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "tightenDomain" req ["n", "constraints", "lo", "hi", "p", "k", "steps"]
  let n ← natField req "n"
  let fs ← (← arrField req "constraints").toList.mapM (parseDynExpr dops n 0)
  let lo ← parseVecFixed dops.readExact n (← field req "lo")
  let hi ← parseVecFixed dops.readExact n (← field req "hi")
  let (p, k, steps) ← aux_tuning req
  match LevelSet.tightenDomainFloat p k steps fs ⟨lo, hi⟩ with
  | none => pure [("empty", Json.bool true)]
  | some B => pure [("empty", Json.bool false), ("lo", printVec dops.showExact B.inf),
      ("hi", printVec dops.showExact B.sup)]

/-- `levelSet.intersectSound`: `LevelSet.intersectSoundFloat`. -/
def handleLevelSetIntersectSound (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "intersectSound" req ["n", "f", "S", "tol", "p", "k", "steps"]
  let n ← natField req "n"
  let f ← parseDynExpr dops n 0 (← field req "f")
  let S ← parsePolyZonotopeFixed dops.readExact n (← field req "S")
  let tol ← aux_scalar dops req "tol"
  let (p, k, steps) ← aux_tuning req
  match LevelSet.intersectSoundFloat p k steps f tol (hashedColumnOrder #[]) S with
  | none => pure [("empty", Json.bool true), ("box", Json.bool false)]
  | some (.inl B) => pure [("empty", Json.bool false), ("box", Json.bool true),
      ("lo", printVec dops.showExact B.inf), ("hi", printVec dops.showExact B.sup)]
  | some (.inr P) => pure [("empty", Json.bool false), ("box", Json.bool false),
      ("Z", printPolyZonotope dops.showExact P)]

/-- The comparison `le`, `lt` or `eq` of a constraint. -/
private def aux_compOp (j : Json) : Except String CORALean.Real.CompOp := do
  match (← field j "op").getStr? with
  | .ok "le" => pure .le
  | .ok "lt" => pure .lt
  | .ok "eq" => pure .eq
  | _ => throw "levelSet: `op` must be \"le\", \"lt\" or \"eq\""

/-- `levelSet.decideBox`: `LevelSet.funHanFloat`, `LevelSet.containsBoxFloat` and
`LevelSet.isIntersectingBoxFloat`. -/
def handleLevelSetDecideBox (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "decideBox" req ["n", "constraints", "lo", "hi", "tol", "p"]
  let n ← natField req "n"
  let cs ← (← arrField req "constraints").toList.mapM fun j => do
    pure (← parseDynExpr dops n 0 (← field j "f"), ← aux_compOp j)
  let B : Interval (Vec 𝕋 n) := ⟨← parseVecFixed dops.readExact n (← field req "lo"),
    ← parseVecFixed dops.readExact n (← field req "hi")⟩
  let tol ← aux_scalar dops req "tol"
  if le zero tol = false then throw "levelSet.decideBox: `tol` must not be negative"
  let p ← natOrDefault req "p" 20
  let values := cs.map fun c => match LevelSet.funHanFloat p c.1 B with
    | none => Json.null
    | some r => Json.mkObj [("lo", printVec dops.showExact r.inf),
        ("hi", printVec dops.showExact r.sup)]
  pure [("values", Json.arr values.toArray),
    ("contains", Json.bool (LevelSet.containsBoxFloat p cs B)),
    ("isIntersecting", Json.bool (LevelSet.isIntersectingBoxFloat p tol cs B))]

/-- The set of the request: the steps `f` of `program`, each with its comparison of `ops`. -/
private def aux_exprSet (dops : DtypeOps 𝕋) (req : Json) : Except String (ExprLevelSet 𝕋) := do
  let steps ← arrField req "program"
  -- a guaranteed dtype has no value for these constants
  if dops.guaranteed && steps.any fun st => (fieldOpt st "v").any fun v =>
      v == Json.null || v == Json.str "inf" || v == Json.str "-inf" then
    throw "levelSet: a constant that is not finite"
  let program ← exprProgram dops steps
  let f ← arrField req "f"
  let ops ← arrField req "ops"
  if f.size ≠ ops.size then throw "levelSet: `f` and `ops` need the same length"
  let cs ← (f.zip ops).mapM fun (j, op) => do
    let e ← match j.getNat? with
      | .ok k => program.getD k (.error s!"levelSet: no step {k}")
      | .error _ => throw "levelSet: `f` lists steps"
    pure (e, ← aux_compOp (Json.mkObj [("op", op)]))
  pure ⟨cs.toList⟩

/-- A set as its `trees` and `ops`; `null` without constraints, CORA.cpp's `nullopt`. -/
private def aux_printSet (dops : DtypeOps 𝕋) (L : ExprLevelSet 𝕋) : Json :=
  if L.constraints.isEmpty then Json.null else
    Json.mkObj [("trees", Json.arr (L.constraints.map fun c =>
        Json.str (exprTreeText dops c.1)).toArray),
      ("ops", Json.arr (L.constraints.map fun c => Json.str (match c.2 with
        | .le => "le"
        | .lt => "lt"
        | .eq => "eq")).toArray)]

/-- `levelSet.complement` (`ExprLevelSet.complement_exact`). -/
def handleLevelSetComplement (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "complement" req ["program", "f", "ops"]
  match (← aux_exprSet dops req).complement with
  | some C => pure [("L", aux_printSet dops C)]
  | none => throw "not_supported: only a single constraint with '<' or '<=' has a complement"

/-- `levelSet.splitEquality` (`ExprLevelSet.splitEquality_exact`). -/
def handleLevelSetSplitEquality (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "splitEquality" req ["program", "f", "ops"]
  let (eq, ineq) := (← aux_exprSet dops req).splitEquality
  pure [("eq", aux_printSet dops eq), ("ineq", aux_printSet dops ineq)]

/-- `levelSet.lift` (`ExprLevelSet.lift_exact`): the coordinates `dims` of `N`. -/
def handleLevelSetLift (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "lift" req ["program", "f", "ops", "N", "dims"]
  let N ← natField req "N"
  let dims ← (← arrField req "dims").mapM (·.getNat?)
  if dims.any (N ≤ ·) then throw "levelSet.lift: `dims` must be below `N`"
  pure [("L", aux_printSet dops (← (← aux_exprSet dops req).lift dims.toList))]

/-- Every op of `levelSet.`, without the prefix. -/
def levelSetOpNames : List String :=
  [ "intersect", "intersectSound", "tightenDomain", "decideBox", "complement", "splitEquality",
    "lift" ]

/-- `op` of `levelSet.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleLevelSetOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "intersect" => some (handleLevelSetIntersect dops req)
  | "intersectSound" => some (handleLevelSetIntersectSound dops req)
  | "tightenDomain" => some (handleLevelSetTighten dops req)
  | "decideBox" => some (handleLevelSetDecideBox dops req)
  | "complement" => some (handleLevelSetComplement dops req)
  | "splitEquality" => some (handleLevelSetSplitEquality dops req)
  | "lift" => some (handleLevelSetLift dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
