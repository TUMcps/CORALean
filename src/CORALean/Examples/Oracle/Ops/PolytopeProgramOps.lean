import CORALean.Global.LinProg.HalfspacePrograms
import CORALean.Examples.Oracle.Ops.WireScalars

/-!
# `polytope.programs`, `polytope.hullPrograms`, `polytope.boxPrograms`: CORA.cpp's linear programs

CORA.cpp's `priv_linear_programs.cpp` and `linear_programs.cpp` on `linprogFloat`
(`Global/LinProg/HalfspacePrograms.lean`), at `nearest` only. The polytope `P` is `{"n", "A", "b",
"Ae", "be"}` (rows as lists; `Ae`, `be` optional). `programs` takes `directions` and answers the
supports, `isEmpty`, `isBounded` (`null` in 1D), `boxBounds` and `chebyshev`; `hullPrograms` takes
`points` and `queries` (`inHull`, `extreme`); `boxPrograms` takes `lb`, `ub`, `costs`.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A list of rows of `n` scalars, `#[]` if the field is missing. -/
private def aux_rows (dops : DtypeOps 𝕋) (j : Json) (name : String) (n : ℕ) :
    Except String (Array (Array 𝕋)) :=
  match fieldOpt j name with
  | none | some Json.null => pure #[]
  | some (Json.arr rows) => rows.mapM fun row => do
    let v ← readFloatScalars dops (Json.mkObj [(name, row)]) name
    if v.size ≠ n then throw s!"`{name}`: a row has {v.size} entries, expected {n}"
    pure v
  | some _ => throw s!"polytope programs: field `{name}` must be a list of rows"

/-- The polytope in field `name`. -/
private def aux_polytope (dops : DtypeOps 𝕋) (req : Json) (name : String) :
    Except String (HalfspaceRows 𝕋) := do
  let j ← field req name
  let n ← natField j "n"
  let A ← aux_rows dops j "A" n
  let b ← readFloatScalars dops j "b"
  let Ae ← aux_rows dops j "Ae" n
  let be ← readFloatScalars dops j "be"
  if A.size ≠ b.size || Ae.size ≠ be.size then
    throw "polytope programs: `A` and `b`, `Ae` and `be` need as many rows as offsets"
  pure { n, A, b, Ae, be }

/-- A list of points (rows of scalars) in field `name`. -/
private def aux_points (dops : DtypeOps 𝕋) (req : Json) (name : String) :
    Except String (Array (Array 𝕋)) :=
  match fieldOpt req name with
  | none => pure #[]
  | some (Json.arr rows) =>
    rows.mapM fun row => readFloatScalars dops (Json.mkObj [(name, row)]) name
  | some _ => throw s!"polytope programs: field `{name}` must be a list of points"

/-- A result that is none as `null`. -/
private def aux_option {α : Type} (f : α → Json) : Option α → Json
  | none => Json.null
  | some a => f a

/-- A support value for the wire. -/
private def aux_showSupport (dops : DtypeOps 𝕋) (s : HalfspaceSupport 𝕋) : Json :=
  let status := match s.status with
    | .optimal => "optimal"
    | .infeasible => "infeasible"
    | .unbounded => "unbounded"
  Json.mkObj [("status", Json.str status), ("value", showFloatScalar dops s.value),
    ("x", showFloatScalars dops s.x)]

/-- The refusal of a guaranteed dtype: the solver branches on rounded values. -/
private def aux_refuse (dops : DtypeOps 𝕋) (op : String) : Except String Unit :=
  if dops.guaranteed then
    throw s!"{op}: not served at the guaranteed dtype `{dops.label}`: the solver branches on \
      rounded values; use dtype `nearest`"
  else pure ()


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `polytope.programs`: CORA.cpp's `priv_linear_programs.cpp` on a polytope. -/
def handlePolytopePrograms (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "programs" req ["P", "directions"]
  aux_refuse dops "programs"
  let H ← aux_polytope dops req "P"
  -- the support functions along the directions, to the upper and the lower side
  let supports ← (← aux_points dops req "directions").mapM fun d => do
    let up ← supportFloat H d true
    let low ← supportFloat H d false
    pure (Json.mkObj [("upper", aux_showSupport dops up), ("lower", aux_showSupport dops low)])
  -- emptiness and boundedness (CORA.cpp reads the vertices in one dimension)
  let isEmpty ← if H.n = 1 then pure Json.null else do pure (Json.bool (← isEmptyFloat H))
  let isBounded ← if H.n = 1 then pure Json.null else do pure (Json.bool (← isBoundedFloat H))
  -- the box of the coordinates and the Chebyshev center
  let box ← boxBoundsFloat H
  let center ← chebyshevCenterFloat H
  pure [("supports", Json.arr supports), ("isEmpty", isEmpty), ("isBounded", isBounded),
    ("boxBounds", aux_option (fun (lo, hi) => Json.mkObj [("lower", showFloatScalars dops lo),
      ("upper", showFloatScalars dops hi)]) box),
    ("chebyshev", aux_option (showFloatScalars dops) center)]

/-- `polytope.hullPrograms`: membership in a hull and the extreme points of a cloud. -/
def handlePolytopeHullPrograms (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "hullPrograms" req ["points", "queries"]
  aux_refuse dops "hullPrograms"
  let points ← aux_points dops req "points"
  let inHull ← (← aux_points dops req "queries").mapM fun x => do
    pure (Json.bool (← inHullFloat points x))
  let extreme ← extremePointsFloat points
  pure [("inHull", Json.arr inHull),
    ("extreme", Json.arr (extreme.map fun i => Json.num (i : Nat)))]

/-- `polytope.boxPrograms`: `Polytope::linear_programs`, the programs over a polytope and a box. -/
def handlePolytopeBoxPrograms (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "boxPrograms" req ["P", "lb", "ub", "costs"]
  aux_refuse dops "boxPrograms"
  let H ← aux_polytope dops req "P"
  let programs := boxProgramsFloat H (← readFloatScalars dops req "lb")
    (← readFloatScalars dops req "ub")
  let costs ← aux_points dops req "costs"
  -- per cost the range and the maximum
  let ranges ← costs.mapM fun f => do
    pure (aux_option (fun (lo, hi) => Json.arr #[showFloatScalar dops lo, showFloatScalar dops hi])
      (← programs.rangeFloat f))
  let maxima ← costs.mapM fun f => do
    pure (aux_option (fun (m : BoxMaximum 𝕋) => Json.mkObj [("value", showFloatScalar dops m.value),
      ("x", showFloatScalars dops m.x)]) (← programs.maximumFloat f))
  let (lo, hi) ← programs.boundsFloat
  let center ← programs.chebyshevCenterFloat
  pure [("empty", Json.bool (← programs.isEmptyFloat)), ("ranges", Json.arr ranges),
    ("maxima", Json.arr maxima),
    ("bounds", Json.mkObj [("lower", showFloatScalars dops lo),
      ("upper", showFloatScalars dops hi)]),
    ("chebyshev", aux_option (showFloatScalars dops) center)]

/-- The ops of this file, without the `polytope.` prefix. -/
def polytopeProgramOpNames : List String := ["programs", "hullPrograms", "boxPrograms"]

/-- `op` of `polytope.`, run; `none` for a name this file does not serve. -/
def handlePolytopeProgramOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "programs" => some (handlePolytopePrograms dops req)
  | "hullPrograms" => some (handlePolytopeHullPrograms dops req)
  | "boxPrograms" => some (handlePolytopeBoxPrograms dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
