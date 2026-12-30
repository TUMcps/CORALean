import CORALean.Examples.Oracle.Ops.CheckOps
import CORALean.Global.LinProg.HalfspacePrograms
import CORALean.Global.LinProg.HalfspaceCompact
import CORALean.Global.LinProg.Certify.Operations.Certify
import CORALean.Global.LinProg.Certify.Operations.EqualCertified
import CORALean.Global.LinProg.Certify.Operations.KeepRowsCertified
import CORALean.Global.LinProg.Certify.Theorems.ExtremePointsCertifiedExact
import CORALean.Global.LinProg.Certify.Operations.OfHalfspaces
import CORALean.ContSet.ConZonotope.Float.Operations.IsDisjointHPolytopeLP
import CORALean.ContSet.Conversion.Float.Operations.Basic
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.Examples.Oracle.Ops.WireScalars
import CORALean.Global.LinProg.Certify.Operations.RowsPointsCertified

/-!
# `polytope.programs`, `polytope.hullPrograms`, `polytope.boxPrograms`: CORA.cpp's linear programs

CORA.cpp's programs on `linprogFloat` (`isIntersectingExact`: a common point with another set); `P`
is `{"n", "A", "b", "Ae", "be"}`. `programs` (`directions`), `hullPrograms` (`points`, `queries`),
`boxPrograms` (`lb`, `ub`, `costs`), `compactRows` (`f`, `tol`). At a guaranteed dtype, or with
`certify` at `nearest`, `programs` and `boxPrograms` answer only what is proved
(`LinProg.certify_sound`), else `null`: `upper`, `lower`, `boxBounds`, `bounds` and `ranges` bound
the values; emptiness is `true` by Farkas, `false` by a point. `hullPrograms` (`nearest`) with
`certify`: proved weights; `hullWeights` (`points`, `x`, `support`): the same without a solver.
`keepRows` (`keep`): the rows left out are redundant; `containsRows`, `isequalRows`: proved by rows.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.5, Claude Opus 5.6
-- Written:       16-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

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

/-- The unit costs `e_j`, `-e_j` of every coordinate, after `costs` and their negations. -/
private def aux_costs (n : ℕ) (costs : List (Array 𝕋)) : List (Array 𝕋) :=
  (costs ++ (List.range n).map fun j => (Array.replicate n zero).set! j one).flatMap
    fun f => [f, f.map neg]

/-- The lower bound of the cost `2k` and the upper bound of its negation `2k + 1` (negated). -/
private def aux_bounds (qs : List (Array 𝕋 × LinProgCertificate 𝕋)) (k : ℕ) :
    Option 𝕋 × Option 𝕋 :=
  ((qs.getD (2 * k) (#[], ⟨none, none, none, false⟩)).2.lower,
    (qs.getD (2 * k + 1) (#[], ⟨none, none, none, false⟩)).2.lower.map neg)

/-- Emptiness from the certificates: `true` if proved empty, `false` if a point is, else `null`. -/
private def aux_empty (qs : List (Array 𝕋 × LinProgCertificate 𝕋)) : Json :=
  if qs.any (·.2.empty) then Json.bool true
  else if qs.any (·.2.point.isSome) then Json.bool false else Json.null

/-- The certified box of the coordinates `m, …, m + n - 1` of the costs, `null` where unproved. -/
private def aux_box (dops : DtypeOps 𝕋) (qs : List (Array 𝕋 × LinProgCertificate 𝕋)) (m n : ℕ) :
    Json × Bool :=
  let b := (List.range n).map fun j => aux_bounds qs (m + j)
  (Json.mkObj [("lower", Json.arr (b.map (showCertified dops ·.1)).toArray),
    ("upper", Json.arr (b.map (showCertified dops ·.2)).toArray)],
    b.all fun (lo, hi) => lo.isSome && hi.isSome)

/-- The polytope `P` of a checked program without its rows of offset `"inf"`, and whether the rest
is finite. -/
private def aux_checkedPolytope (dops : DtypeOps 𝕋) (req : Json) :
    Except String (HalfspaceRows 𝕋 × Bool) := do
  let P := dropVacuousRows (← field req "P") "A" "b"
  let H ← readHalfspaceRows dops (Json.mkObj [("P", P)]) "P"
  pure (H, finiteFields P ["A", "b", "Ae", "be"])

/-- `polytope.programs` at a guaranteed dtype: the supports and the box certified. -/
private def aux_programsCertified (dops : DtypeOps 𝕋) (H : HalfspaceRows 𝕋)
    (directions : Array (Array 𝕋)) (finite : Bool) : Resp := do
  if H.n = 0 then throw "programs: checked, the polytope needs a coordinate"
  -- the programs of the directions and of the coordinates, checked
  let qs ← if !finite then pure [] else
    (LinProg.ofHalfspaces H #[] #[]).certify (aux_costs H.n directions.toList)
  let supports := (List.range directions.size).map fun k =>
    let (lo, hi) := aux_bounds qs k
    Json.mkObj [("upper", showCertified dops hi), ("lower", showCertified dops lo)]
  let (box, bounded) := aux_box dops qs directions.size H.n
  pure [("supports", Json.arr supports.toArray), ("isEmpty", aux_empty qs),
    ("isBounded", if bounded then Json.bool true else Json.null), ("boxBounds", box),
    ("chebyshev", Json.null)]

/-- `polytope.boxPrograms` checked: the ranges, maxima and bounds certified, over the program `lp`
of the polytope and the box. -/
private def aux_boxProgramsCertified (dops : DtypeOps 𝕋) (H : HalfspaceRows 𝕋) (lp : LinProg 𝕋)
    (costs : Array (Array 𝕋)) (finite : Bool) : Resp := do
  if H.n = 0 then throw "boxPrograms: checked, the polytope needs a coordinate"
  -- the programs of the costs and of the coordinates, checked
  let qs ← if !finite then pure [] else lp.certify (aux_costs H.n costs.toList)
  let ranges := (List.range costs.size).map fun k =>
    let (l, u) := aux_bounds qs k
    Json.arr #[showCertified dops l, showCertified dops u]
  let maxima := (List.range costs.size).map fun k =>
    Json.mkObj [("value", showCertified dops (aux_bounds qs k).2),
      ("x", match (qs.getD (2 * k + 1) (#[], ⟨none, none, none, false⟩)).2.point with
        | some p => Json.arr (p.map fun v => Json.str (dops.showExact v))
        | none => Json.null)]
  pure [("empty", aux_empty qs), ("ranges", Json.arr ranges.toArray),
    ("maxima", Json.arr maxima.toArray), ("bounds", (aux_box dops qs costs.size H.n).1),
    ("chebyshev", Json.null)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `polytope.programs`: CORA.cpp's `priv_linear_programs.cpp` on a polytope. -/
def handlePolytopePrograms (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "programs" req ["P", "directions", "certify"]
  if dops.guaranteed || (← certifyField req) then
    let (H, finite) ← aux_checkedPolytope dops req
    return ← aux_programsCertified dops H (← aux_points dops req "directions")
      (finite && finiteFields req ["directions"])
  let H ← readHalfspaceRows dops req "P"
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
  checkFields "hullPrograms" req ["points", "queries", "certify"]
  dops.requireNearestSolver "hullPrograms"
  let points ← aux_points dops req "points"
  -- checked at `nearest`: a membership only with weights that hold exactly
  if ← certifyField req then
    -- not finite: no membership is claimed and every point stays
    if !finiteFields req ["points", "queries"] then
      return [("inHull", Json.arr ((← aux_points dops req "queries").map fun _ => Json.bool false)),
        ("extreme", Json.arr ((List.range points.size).map fun i => Json.num (i : Nat)).toArray)]
    let inHull ← (← aux_points dops req "queries").mapM fun x => do
      pure (Json.bool (← LinProg.inHullCertified points x))
    let extreme ← LinProg.extremePointsCertified points
    return [("inHull", Json.arr inHull),
      ("extreme", Json.arr (extreme.map fun i => Json.num (i : Nat)))]
  let inHull ← (← aux_points dops req "queries").mapM fun x => do
    pure (Json.bool (← inHullFloat points x))
  let extreme ← extremePointsFloat points
  pure [("inHull", Json.arr inHull),
    ("extreme", Json.arr (extreme.map fun i => Json.num (i : Nat)))]

/-- `polytope.hullWeights`: whether exact weights on the points at the positions `support` prove the
point `x` in the hull of the points (`LinProg.hullWeights`); no solver runs. -/
def handlePolytopeHullWeights (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "hullWeights" req ["points", "x", "support"]
  let x ← readFloatScalars dops req "x"
  let support ← (← arrField req "support").toList.mapM fun j => j.getNat?
  let finite := finiteFields req ["points", "x"]
  pure [("inHull",
    Json.bool (finite && (LinProg.hullWeights (← aux_points dops req "points") x support).isSome))]

/-- `polytope.boxPrograms`: `Polytope::linear_programs`, the programs over a polytope and a box. -/
def handlePolytopeBoxPrograms (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "boxPrograms" req ["P", "lb", "ub", "costs", "certify"]
  -- checked: at a guaranteed dtype with the box as rows, at `nearest` as the solver's bounds
  let certify ← if dops.guaranteed then pure false else certifyField req
  if dops.guaranteed || certify then
    let (H, finite) ← aux_checkedPolytope dops req
    let lp ← if dops.guaranteed then
        pure (LinProg.ofHalfspaces H (← readFloatBounds dops req "lb")
          (← readFloatBounds dops req "ub"))
      else pure { LinProg.ofHalfspaces H #[] #[] with
        lb := ← readFloatScalars dops req "lb", ub := ← readFloatScalars dops req "ub" }
    return ← aux_boxProgramsCertified dops H lp (← aux_points dops req "costs")
      (finite && finiteFields req ["costs"])
  let H ← readHalfspaceRows dops req "P"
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

/-- The rows for the wire. -/
private def aux_showRows (dops : DtypeOps 𝕋) (A : Array (Array 𝕋)) (b : Array 𝕋) :
    List (String × Json) :=
  [("A", Json.arr (A.map (showFloatScalars dops))), ("b", showFloatScalars dops b)]

/-- `polytope.compactRows`: one of CORA.cpp's normalizations and first compactions of the rows
(`HalfspaceCompact.lean`), `f` naming it, `tol` the closeness of the offsets of `compactZeros`
(`compactToEquality` takes exactly opposite rows only). -/
def handlePolytopeCompactRows (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "compactRows" req ["P", "f", "tol"]
  if dops.guaranteed then
    throw s!"compactRows: not served at the guaranteed dtype `{dops.label}`: the tests of zero and \
      closeness branch on rounded values; use dtype `nearest`"
  let H ← readHalfspaceRows dops req "P"
  let tol ← match fieldOpt req "tol" with
    | some t => readFloatScalar dops "tol" t
    | none => pure zero
  -- the rows of the result, with the equalities
  let rows := fun (G : HalfspaceRows 𝕋) => aux_showRows dops G.A G.b ++
    [("Ae", Json.arr (G.Ae.map (showFloatScalars dops))), ("be", showFloatScalars dops G.be)]
  match ← strField req "f" with
  | "normalizeOffsets" => pure (rows H.normalizeOffsetsFloat)
  | "normalizeRows" => match H.normalizeRowsFloat with
    | some G => pure (rows G)
    | none => throw "compactRows: the dtype has no machine square root"
  | "equalityToInequality" =>
    let (A, b) := H.equalityToInequalityFloat
    pure (aux_showRows dops A b)
  | "compactZeros" =>
    let (G, empty) := H.compactZerosFloat tol
    pure (rows G ++ [("empty", Json.bool empty)])
  | "compactToEquality" => pure (rows H.compactToEqualityFloat)
  | f => throw s!"compactRows: unknown `f` `{f}`"

/-- `polytope.keepRows`: whether the inequality rows of `P` at the positions `keep` alone, with all
equalities, are proved the same set (`LinProg.keepRowsCertified`); a hint of any origin. -/
def handlePolytopeKeepRows (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "keepRows" req ["P", "keep"]
  let H ← readHalfspaceRows dops req "P"
  if H.n = 0 then throw "keepRows: the polytope needs a coordinate"
  let keep ← (← arrField req "keep").toList.mapM fun j => j.getNat?
  let finite := finiteFields (← field req "P") ["A", "b", "Ae", "be"]
  pure [("proved", Json.bool (finite && (LinProg.keepRowsCertified H keep).isSome))]

/-- `polytope.isIntersectingExact`: CORA.cpp's exact test of a polytope and a zonotope `Z` or a
constrained zonotope `cZ` (`ConZonotope.isDisjointHPolytopeLP`), `threshold` its `kPolytopeMeet`,
the double `1e-6`, unless given; `value` is `false` only where the sets are proved apart. -/
def handlePolytopeIsIntersectingExact (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "isIntersectingExact" req ["P", "Z", "cZ", "threshold"]
  let P ← parseHPolytope dops.readExact (← field req "P")
  let cZ : ConZonotope 𝕋 (Vec 𝕋 P.n) ← match fieldOpt req "Z", fieldOpt req "cZ" with
    | some j, none => do pure (← parseZonotopeFixed dops.readExact P.n j).conZonotope
    | none, some j => parseConZonotopeFixed dops.readExact P.n j
    | _, _ => throw "isIntersectingExact: give exactly one of `Z` and `cZ`"
  let εj := (fieldOpt req "threshold").getD (Json.str "4722366482869645*2^-72")
  let ε ← dops.readExact "threshold" (← scalarField (Json.mkObj [("threshold", εj)]) "threshold")
  if !ltStrict zero ε then throw "isIntersectingExact: `threshold` must be positive"
  let q ← cZ.excessHPolytope dops.guaranteed P.P
  let apart := cZ.isDisjointHPolytopeLP dops.guaranteed P.P ε
  pure [("value", Json.bool !apart),
    ("lower", showCertified dops q.lower), ("empty", Json.bool q.empty)]

/-- `polytope.containsRows`: whether the halfspace polytope `P` is proved to lie in `S` by their
rows, up to `tol` (`LinProg.containedCertified`). -/
def handlePolytopeContainsRows (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "containsRows" req ["S", "P", "tol"]
  let tol ← readFloatScalar dops "tol" (← field req "tol")
  valueBool (LinProg.containedCertified tol (← readFiniteRows dops req "S")
    (← readFiniteRows dops req "P"))

/-- `polytope.isequalRows`: whether `P` and `S` are proved equal by their rows, up to `tol`
(`LinProg.equalCertified`). -/
def handlePolytopeIsequalRows (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "isequalRows" req ["P", "S", "tol"]
  let tol ← readFloatScalar dops "tol" (← field req "tol")
  valueBool (LinProg.equalCertified tol (← readFiniteRows dops req "P")
    (← readFiniteRows dops req "S"))

/-- `polytope.provedPoints`: the points, if each holds the rows of `P` up to `tol`
(`HalfspaceRows.pointsCertified`). -/
def handlePolytopeProvedPoints (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "provedPoints" req ["P", "points", "tol"]
  let H ← readFiniteRows dops req "P"
  showPoints dops (H.pointsCertified (← readFloatScalar dops "tol" (← field req "tol"))
    (← readPoints dops req H.n))

/-- The ops of this file, without the `polytope.` prefix. -/
def polytopeProgramOpNames : List String :=
  ["programs", "hullPrograms", "hullWeights", "boxPrograms", "compactRows", "keepRows",
    "isIntersectingExact", "containsRows", "isequalRows", "provedPoints"]

/-- `op` of `polytope.`, run; `none` for a name this file does not serve. -/
def handlePolytopeProgramOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "programs" => some (handlePolytopePrograms dops req)
  | "hullPrograms" => some (handlePolytopeHullPrograms dops req)
  | "hullWeights" => some (handlePolytopeHullWeights dops req)
  | "boxPrograms" => some (handlePolytopeBoxPrograms dops req)
  | "compactRows" => some (handlePolytopeCompactRows dops req)
  | "keepRows" => some (handlePolytopeKeepRows dops req)
  | "isIntersectingExact" => some (handlePolytopeIsIntersectingExact dops req)
  | "containsRows" => some (handlePolytopeContainsRows dops req)
  | "isequalRows" => some (handlePolytopeIsequalRows dops req)
  | "provedPoints" => some (handlePolytopeProvedPoints dops req)
  | _ => handlePolytopeCheckOp dops op req

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
