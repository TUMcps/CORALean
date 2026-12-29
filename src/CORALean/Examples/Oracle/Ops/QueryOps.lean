import CORALean.ContSet.Capsule.Float.Operations.Isnan
import CORALean.ContSet.Conversion.Float.Operations.Basic
import CORALean.ContSet.Interval.Float.Operations.Basic
import CORALean.ContSet.Taylm.Float.Operations.Times
import CORALean.ContSet.VPolytope.Float.Operations.Basic
import CORALean.ContSet.Zonotope.Float.Operations.Basic
import CORALean.DiscrDynamics.MarkovChain.Operations.BuildFloat
import CORALean.DiscrDynamics.MarkovChain.Operations.StretchFloat
import CORALean.Examples.Oracle.Ops.NonlinearSysOps
import CORALean.Examples.Oracle.Ops.PartitionCodec
import CORALean.Examples.Oracle.Ops.SpectraShadowOps

/-!
# The queries: an answer read off the stored data

`query.<name>`: the raw fields of one object, the reply what CORALean reads off the object it parses
from them: a dimension, a size, a count, a stored field, or the entries in another order. Nothing is
computed. `isnan`, `reshape`, `subsref`, `subsasgn` and `hasNoVertex` run a definition with a
theorem; the others have nothing to prove.

The wire holds finite numbers only, so `isnan` puts a NaN (`0 / 0`) at the positions that the
request names.

## Inputs
* `dops` – dtype operations
* `name` – name of the operation after the dot
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The string of the field `name`. -/
private def aux_string (req : Json) (name : String) : Except String String := do
  match (← field req name).getStr? with
  | .ok s => pure s
  | .error _ => throw s!"field `{name}` must be a string"

/-- Whether the field `name` is `true`. -/
private def aux_flag (req : Json) (name : String) : Bool :=
  (fieldOpt req name).bind (·.getBool?.toOption) == some true

/-- The dimension of the set `j` of the class `cls`, read off the parsed structure. -/
private def aux_dimOf (dops : DtypeOps 𝕋) (cls : String) (req j : Json) : Except String Nat := do
  match cls with
  | "zonotope" => pure (← parseZonotope dops.readExact j).n
  | "zonoBundle" => pure (← parseZonoBundle dops.readExact j).n
  | "capsule" => pure (← parseCapsule dops.readExact j).n
  | "ellipsoid" => pure (← parseEllipsoid dops.readExact j).n
  | "polytope" =>
    if (fieldOpt j "V").isSome then pure (← parseVPolytope dops.readExact j).n
    else pure (← parseHPolytope dops.readExact j).n
  | "spectraShadow" => pure (← parseSpectraShadow dops req "set").n
  | "interval" => pure (← parseBox dops.readExact j).n
  -- the set of the means
  | "probZonotope" => pure (← parseZonotope dops.readExact (← field j "Z")).n
  -- every piece is a polytope of the plane
  | "polygon" => do
    let _ ← (← arrField j "pieces").mapM (parseVPolytopeFixed dops.readExact 2)
    pure 2
  | "levelSet" => do
    let n ← natField j "n"
    let _ ← (← arrField j "f").mapM (parseDynExpr dops n 0)
    pure n
  -- the sets without numbers
  | "emptySet" | "fullspace" => natField j "n"
  | _ => throw s!"dim: unknown class `{cls}`"

/-- The rows, the columns and the count of the matrices of the matrix set `j`. -/
private def aux_matrixShape (dops : DtypeOps 𝕋) (cls : String) (j : Json) :
    Except String (Nat × Nat × Option Nat) := do
  match cls with
  | "matZonotope" =>
    let d ← parseMatZonotope dops.readExact j
    pure (d.r, d.c, some d.Z.h)
  | "intervalMatrix" =>
    let b ← parseBoxMat dops.readExact j
    pure (b.r, b.c, none)
  -- the vertices beside their shape, so that a list without one has a shape too
  | "matPolytope" =>
    let (r, c) := (← natField j "r", ← natField j "c")
    let Vs ← (← arrField j "V").mapM fun v => do
      let d ← parseMatDyn dops.readExact v
      if d.r = r ∧ d.c = c then pure () else throw "a vertex has another shape"
    pure (r, c, some Vs.size)
  | _ => throw s!"query: `{cls}` is no class of matrix sets"

/-- The sizes of the elements of an interval: `(n)`, or `(r, c)` with `"matrix": true`. -/
private def aux_elemShape (dops : DtypeOps 𝕋) (req : Json) : Except String (List Nat) := do
  let b ← parseBoxMat dops.readExact (← field req "set")
  if aux_flag req "matrix" then pure [b.r, b.c]
  else if b.c = 1 then pure [b.r] else throw "a vector is one column"

/-- The entries of `M` at the positions of the field `name`, counted row by row, set to NaN. -/
private def aux_withNaN (req : Json) (name : String) {r c : Nat} (M : Mat 𝕋 r c) :
    Except String (Mat 𝕋 r c) := do
  let at' ← if (fieldOpt req name).isSome then natArrField req name else pure #[]
  pure (Matrix.of fun i j =>
    if at'.contains (i.val * c + j.val) then FloatOps.divUp FloatOps.zero FloatOps.zero else M i j)

/-- Whether the interval or the capsule of the request holds a NaN. -/
private def aux_isnan (dops : DtypeOps 𝕋) (req : Json) : Except String Bool := do
  let j ← field req "set"
  match ← aux_string req "class" with
  | "interval" =>
    let b ← parseBoxMat dops.readExact j
    let I : Interval (Mat 𝕋 b.r b.c) :=
      ⟨← aux_withNaN req "nanInf" b.I.inf, ← aux_withNaN req "nanSup" b.I.sup⟩
    pure (I.isnan (𝕋 := 𝕋))
  | "capsule" =>
    let d ← parseCapsule dops.readExact j
    let nan : 𝕋 := FloatOps.divUp FloatOps.zero FloatOps.zero
    let C : Capsule 𝕋 d.n :=
      { c := if aux_flag req "nanC" then fun _ => nan else d.C.c,
        g := if aux_flag req "nanG" then fun _ => nan else d.C.g,
        r := if aux_flag req "nanR" then nan else d.C.r,
        I_error := d.C.I_error }
    pure C.isnan
  | cls => throw s!"isnan: unknown class `{cls}`"

/-- The interval `{"inf", "sup"}` in the shape `rows × cols`, row by row (a vector without
`cols`), or the matrix zonotope in the shape `rows × cols`, column by column. -/
private def aux_reshape (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let j ← field req "set"
  let rows ← natField req "rows"
  match ← aux_string req "class" with
  -- row by row into a vector, then cut into rows where two sizes are asked for
  | "interval" =>
    let b ← parseBoxMat dops.readExact j
    let flat := Interval.flatten b.I
    if (fieldOpt req "cols").isSome then
      let cols ← natField req "cols"
      if h : b.r * b.c = rows * cols then
        let v : Interval (Vec 𝕋 (rows * cols)) := h ▸ flat
        pure [("value", printIntervalMat dops.showExact (Interval.unflatten v))]
      else throw "reshape: the shapes hold another number of entries"
    else if h : b.r * b.c = rows then
      let v : Interval (Vec 𝕋 rows) := h ▸ flat
      pure [("value", printIntervalVec dops.showExact v)]
    else throw "reshape: the shapes hold another number of entries"
  -- column by column, the shape `(rows, cols)`
  | "matZonotope" =>
    let cols ← natField req "cols"
    let d ← parseMatZonotope dops.readExact j
    if h : d.c * d.r = cols * rows then
      pure [("value", printMatZonotope dops.showExact (Zonotope.reshape h d.Z))]
    else throw "reshape: the shapes hold another number of entries"
  | cls => throw s!"reshape: unknown class `{cls}`"

/-- The entries of the interval at the indices, along the rows (`axis` 1) or columns (2). -/
private def aux_take (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "subsref" req ["set", "indices", "axis"]
  let b ← parseBoxMat dops.readExact (← field req "set")
  if (← natField req "axis") = 1 then
    let ⟨_, idx⟩ ← indexArrField req "indices" b.r
    let I : Interval (Fin b.r → Fin b.c → 𝕋) := ⟨b.I.inf, b.I.sup⟩
    let out := I.take idx
    pure [("value", printIntervalMat dops.showExact ⟨Matrix.of out.inf, Matrix.of out.sup⟩)]
  else
    let ⟨_, idx⟩ ← indexArrField req "indices" b.c
    pure [("value", printIntervalMat dops.showExact (Interval.takeCols idx b.I))]

/-- The interval with the entries at the indices replaced, along the rows or the columns. -/
private def aux_assign (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "subsasgn" req ["set", "values", "indices", "axis"]
  let b ← parseBoxMat dops.readExact (← field req "set")
  let v ← parseBoxMat dops.readExact (← field req "values")
  if (← natField req "axis") = 1 then
    let ⟨m, idx⟩ ← indexArrField req "indices" b.r
    if h : v.r = m ∧ v.c = b.c then
      let V : Interval (Mat 𝕋 m b.c) := h.1 ▸ h.2 ▸ v.I
      let I : Interval (Fin b.r → Fin b.c → 𝕋) := ⟨b.I.inf, b.I.sup⟩
      let W : Interval (Fin m → Fin b.c → 𝕋) := ⟨V.inf, V.sup⟩
      let out := I.assign idx W
      pure [("value", printIntervalMat dops.showExact ⟨Matrix.of out.inf, Matrix.of out.sup⟩)]
    else throw "subsasgn: the values have another shape"
  else
    let ⟨m, idx⟩ ← indexArrField req "indices" b.c
    if h : v.r = b.r ∧ v.c = m then
      let V : Interval (Mat 𝕋 b.r m) := h.1 ▸ h.2 ▸ v.I
      pure [("value", printIntervalMat dops.showExact (Interval.assignCols idx b.I V))]
    else throw "subsasgn: the values have another shape"

/-- The stored fields of the spectrahedral shadow `set`. -/
private def aux_copy (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "copy" req ["set"]
  let d ← parseSpectraShadow dops req "set"
  pure [("A0", printMat dops.showExact d.S.A₀),
    ("A", Json.arr ((List.finRange d.S.m).map fun l => printMat dops.showExact (d.S.A l)).toArray),
    ("c", printVec dops.showExact d.S.c),
    ("G", printMat dops.showExact fun (l : Fin d.S.m) (i : Fin d.n) => d.S.G l i)]

/-- The stored data of the Markov chain: the dividers and the columns of every matrix. -/
private def aux_get (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "get" req ["dividers", "states", "T"]
  let ⟨_, P⟩ ← parsePartition dops req
  let N ← natField req "states"
  if N ≠ Float.GridPartition.nrOfCells P + 1 then
    throw "get: the states are the cells and the outside"
  let T ← (← arrField req "T").mapM fun j => do
    let ⟨r, M⟩ ← parseMatColsFixed dops.readExact N j
    if h : r = N then pure (h ▸ M : Mat 𝕋 N N) else throw "get: a matrix of another size"
  let column := fun c : List (Fin N × 𝕋) => Json.mkObj
    [("states", Lean.toJson (c.map fun e => e.1.val).toArray),
      ("values", Json.arr (c.map fun e => Json.str (dops.showExact e.2)).toArray)]
  pure [("field", ← field req "dividers"), ("T", Json.arr (T.map fun M => Json.mkObj [("columns",
    Json.arr ((List.finRange N).map fun j => column (MarkovChain.columnsFloat M j)).toArray)]))]

/-- The model of the box `I`, or its power, as CORALean stores it: the terms and the remainder. -/
private def aux_model (dops : DtypeOps 𝕋) (req : Json) (name : String) : Resp := do
  checkFields name req ["I", "maxOrder", "power"]
  let ⟨n, I⟩ ← parseBox dops.readExact (← field req "I")
  let T := I.taylm (← natField req "maxOrder")
  let p ← natField req "power"
  let U : Fin n → Taylm 𝕋 n := fun i =>
    (List.range (p - 1)).foldl (fun acc _ => acc.times (T i)) (T i)
  let s := fun x : 𝕋 => Json.str (dops.showExact x)
  pure [("T", Json.arr ((List.finRange n).map fun i => Json.mkObj
    [("terms", Json.arr ((U i).terms.map fun a =>
        Json.mkObj [("c", s a.1), ("e", Lean.toJson (Array.ofFn a.2))]).toArray),
      ("rem", Json.mkObj [("inf", s (U i).rem.inf), ("sup", s (U i).rem.sup)])]).toArray)]

/-- Whether the polytope holds no constraint and no vertex. -/
private def aux_emptyObject (dops : DtypeOps 𝕋) (req : Json) : Except String Bool := do
  let j ← field req "set"
  if (fieldOpt j "V").isSome then
    let d ← parseVPolytope dops.readExact j
    pure (d.P.k == 0)
  else
    let d ← parseHPolytope dops.readExact j
    pure (d.P.m == 0 && d.P.me == 0)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `query.<name>`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleQueryOp (dops : DtypeOps 𝕋) (name : String) (req : Json) : Option Resp :=
  match name with
  -- the sizes
  | "dim" => some (do
      checkFields name req ["class", "set"]
      let cls ← aux_string req "class"
      let j ← field req "set"
      if cls = "matZonotope" ∨ cls = "matPolytope" ∨ cls = "intervalMatrix" then
        let (r, c, _) ← aux_matrixShape dops cls j
        pure [("value", Lean.toJson #[r, c])]
      else
        let n ← aux_dimOf dops cls req j
        pure [("value", Lean.toJson n)])
  | "size" => some (do
      checkFields name req ["class", "set", "matrix"]
      let cls ← aux_string req "class"
      if cls = "interval" then
        pure [("value", Lean.toJson (← aux_elemShape dops req).toArray)]
      else
        let (r, c, h) ← aux_matrixShape dops cls (← field req "set")
        pure [("value", Lean.toJson (#[r, c] ++ h.toList.toArray))])
  -- the sizes of an interval
  | "length" => some (do
      checkFields name req ["set", "matrix"]
      let s ← aux_elemShape dops req
      pure [("value", Lean.toJson (if s.contains 0 then 0 else s.foldl max 0))])
  | "isscalar" => some (do
      checkFields name req ["set", "matrix"]
      let s ← aux_elemShape dops req
      pure [("value", Json.bool (s.all (· == 1)))])
  -- the sizes of the matrix sets
  | "isempty" => some (do
      checkFields name req ["class", "set"]
      let (r, c, _) ← aux_matrixShape dops (← aux_string req "class") (← field req "set")
      pure [("value", Json.bool (r == 0 || c == 0))])
  | "numgens" => some (do
      checkFields name req ["set"]
      let (_, _, h) ← aux_matrixShape dops "matZonotope" (← field req "set")
      pure [("value", Lean.toJson (h.getD 0))])
  | "numverts" => some (do
      checkFields name req ["set"]
      let (_, _, h) ← aux_matrixShape dops "matPolytope" (← field req "set")
      pure [("value", Lean.toJson (h.getD 0))])
  -- the queries with a theorem
  | "isnan" => some (do
      checkFields name req ["class", "set", "nanInf", "nanSup", "nanC", "nanG", "nanR"]
      let b ← aux_isnan dops req
      pure [("value", Json.bool b)])
  | "hasNoVertex" => some (do
      checkFields name req ["r", "c", "V"]
      let (r, c) := (← natField req "r", ← natField req "c")
      let Vs ← (← arrField req "V").mapM fun v => do
        let d ← parseMatDyn dops.readExact v
        if h : d.r = r ∧ d.c = c then pure (h.1 ▸ h.2 ▸ d.M : Mat 𝕋 r c)
        else throw "a vertex has another shape"
      let P : VPolytope (Mat 𝕋 r c) :=
        { k := Vs.size, V := fun l => Vs[l],
          I_error := ⟨fun _ _ => FloatOps.zero, fun _ _ => FloatOps.zero⟩ }
      pure [("value", Json.bool P.hasNoVertex)])
  | "reshape" => some (do
      checkFields name req ["class", "set", "rows", "cols"]
      aux_reshape dops req)
  | "subsref" => some (aux_take dops req)
  | "subsasgn" => some (aux_assign dops req)
  -- the stored fields
  | "copy" => some (aux_copy dops req)
  | "get" => some (aux_get dops req)
  | "getCoef" => some (aux_model dops req name)
  | "getRem" => some (aux_model dops req name)
  | "isemptyobject" => some (do
      checkFields name req ["set"]
      let b ← aux_emptyObject dops req
      pure [("value", Json.bool b)])
  | _ => none

/-- Every op of this file, without the `query.` prefix. -/
def queryOpNames : List String :=
  [ "copy", "dim", "get", "getCoef", "getRem", "hasNoVertex", "isempty", "isemptyobject", "isnan",
    "isscalar", "length", "numgens", "numverts", "reshape", "size", "subsasgn", "subsref" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
