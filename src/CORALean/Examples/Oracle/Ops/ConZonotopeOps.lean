import CORALean.ContSet.ConZonotope.Float.Operations.CubMapMerged
import CORALean.ContSet.ConZonotope.Float.Operations.QuadMapTri
import CORALean.ContSet.ConZonotope.Float.Operations.EncloseShared
import CORALean.ContSet.ConZonotope.Float.Instances
import CORALean.ContSet.ConZonotope.Float.Operations.CartProd
import CORALean.ContSet.ConZonotope.Float.Operations.Compact
import CORALean.ContSet.ConZonotope.Float.Operations.FourierMotzkinPasses
import CORALean.ContSet.Interval.Float.Operations.ContractHalfspaceRowSum
import CORALean.ContSet.Interval.Float.Operations.ContractHalfspace
import CORALean.ContSet.ConZonotope.Float.Operations.ConIntersect
import CORALean.ContSet.ConZonotope.Float.Operations.CubMap
import CORALean.ContSet.ConZonotope.Float.Operations.DualBound
import CORALean.ContSet.ConZonotope.Float.Operations.Empty
import CORALean.ContSet.ConZonotope.Float.Operations.IntersectHPolytope
import CORALean.ContSet.ConZonotope.Float.Operations.IntersectHPolytopeFactors
import CORALean.ContSet.ConZonotope.Float.Operations.IntersectStrip
import CORALean.ContSet.ConZonotope.Float.Operations.KsiIterativeFloat
import CORALean.ContSet.ConZonotope.Float.Operations.ContainsPoint
import CORALean.ContSet.ConZonotope.Float.Operations.Intersection
import CORALean.ContSet.ConZonotope.Float.Operations.IsFullDim
import CORALean.ContSet.ConZonotope.Float.Operations.IsDisjointLP
import CORALean.ContSet.ConZonotope.Float.Operations.Isequal
import CORALean.ContSet.ConZonotope.Float.Operations.LinComb
import CORALean.ContSet.ConZonotope.Float.Operations.Mtimes
import CORALean.ContSet.ConZonotope.Float.Operations.Origin
import CORALean.ContSet.ConZonotope.Float.Operations.Plus
import CORALean.ContSet.ConZonotope.Float.Operations.Project
import CORALean.ContSet.ConZonotope.Float.Operations.QuadMap
import CORALean.ContSet.ConZonotope.Float.Operations.Reduce
import CORALean.ContSet.ConZonotope.Float.Operations.Reindex
import CORALean.ContSet.ConZonotope.Float.Operations.RepresentsaEmptySet
import CORALean.ContSet.ConZonotope.Float.Operations.Rescale
import CORALean.ContSet.ConZonotope.Float.Operations.RescaleIterFloat
import CORALean.ContSet.ConZonotope.Float.Operations.Split
import CORALean.ContSet.ConZonotope.Float.Operations.SupportBound
import CORALean.ContSet.Conversion.Float.Operations.Basic
import CORALean.ContSet.Conversion.Float.Operations.ConZonotope_to_IntervalCert
import CORALean.ContSet.Conversion.Float.Operations.ConZonotope_to_IntervalTight
import CORALean.ContSet.ContSet.Operations.Enclose
import CORALean.ContSet.Zonotope.Float.Operations.RightInvCandidate
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.Specification.Instances
import CORALean.ContSet.ConZonotope.Float.Operations.MinkDiffV
import CORALean.ContSet.ConZonotope.Float.Operations.BoundDotDual

/-!
# The constrained-zonotope ops: CORA's `conZonotope` methods

Thin adapters over the float definitions `references/coverage/contSet/conZonotope.md` links.
Operands are `cZ`, `cZ2` (`{"c","G","P","E"}`, or `{"c","G","A","b","E"}` with `A ξ = b`; see
`SetCodec.lean`); a set result is `cZ` (`cZ1`, `cZ2` for a split), a Boolean `value`, a bound
`value`; 0-based indices. `contains` (a point) and `isFullDim` take the certificate as the optional
`H` (default `Zonotope.rightInvCandidate`) and `beta0` (default `0`), and answer `false` for an
equality row `A ξ = b`. `intervalCert` takes the optional dual multipliers `y` (README), `rescale`
the factor ranges `xiL`, `xiU`, `split` an optional box `I`. Not served: `minkDiff`, `polytope`,
the constructor (README).

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       02-November-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

private def aux_set (dops : DtypeOps 𝕋) (name : String) {n : Nat} (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) :
    String × Json :=
  (name, printConZonotope dops.showExact cZ)

/-- Two constrained zonotopes of one dimension in. -/
private def aux_pair (dops : DtypeOps 𝕋) (req : Json) :
    Except String (Σ n : Nat, ConZonotope 𝕋 (Vec 𝕋 n) × ConZonotope 𝕋 (Vec 𝕋 n)) := do
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let c2 ← parseConZonotopeFixed dops.readExact d.n (← field req "cZ2")
  pure ⟨d.n, d.cZ, c2⟩

private def aux_unary (op : String) (dops : DtypeOps 𝕋) (req : Json) (extra : List String)
    (f : {n : Nat} → ConZonotope 𝕋 (Vec 𝕋 n) → ConZonotope 𝕋 (Vec 𝕋 n)) : Resp := do
  checkFields op req ("cZ" :: extra)
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  pure [aux_set dops "cZ" (f d.cZ)]

private def aux_binary (op : String) (dops : DtypeOps 𝕋) (req : Json)
    (f : {n : Nat} → ConZonotope 𝕋 (Vec 𝕋 n) → ConZonotope 𝕋 (Vec 𝕋 n) →
      ConZonotope 𝕋 (Vec 𝕋 n)) : Resp := do
  checkFields op req ["cZ", "cZ2"]
  let ⟨_, a, b⟩ ← aux_pair dops req
  pure [aux_set dops "cZ" (f a b)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `conZonotope.conIntersect`: `cZ ∩_M cZ2`, `M` the `m × n` map into the second set's space. -/
def handleConZonoConIntersect (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "conIntersect" req ["cZ", "cZ2", "R"]
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let d2 ← parseConZonotope dops.readExact (← field req "cZ2")
  let ⟨r, M⟩ ← parseMatColsFixed dops.readExact d.n (← field req "R")
  if h : r = d2.n then
    pure [aux_set dops "cZ" (ConZonotope.conIntersect d.cZ d2.cZ (h ▸ M))]
  else throw s!"conIntersect: `R` has {r} rows, the second set has dimension {d2.n}"

/-- `conZonotope.minkDiffV`: a zonotope minus the hull of the vertices `V`, at least one. -/
def handleConZonoMinkDiffV (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "minkDiffV" req ["Z", "V"]
  let d ← parseZonotope dops.readExact (← field req "Z")
  let ⟨n, k, V⟩ ← parseMatDyn dops.readExact (← field req "V")
  if h : n = d.n then
    match k, V with
    | _ + 1, V => pure [aux_set dops "cZ" (ConZonotope.minkDiffV d.Z fun j i => V (h ▸ i) j)]
    | 0, _ => throw "minkDiffV: needs at least one vertex"
  else throw s!"minkDiffV: `V` has {n} rows, the zonotope has dimension {d.n}"

/-- `conZonotope.cartProd`. -/
def handleConZonoCartProd (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "cartProd" req ["cZ", "cZ2"]
  let a ← parseConZonotope dops.readExact (← field req "cZ")
  let b ← parseConZonotope dops.readExact (← field req "cZ2")
  pure [aux_set dops "cZ" (ConZonotope.cartProd a.cZ b.cZ)]

/-- `conZonotope.mtimes`: `M cZ`, `M` a matrix. -/
def handleConZonoMtimes (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "mtimes" req ["cZ", "M"]
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let ⟨_, M⟩ ← parseMatColsFixed dops.readExact d.n (← field req "M")
  pure [aux_set dops "cZ" (ConZonotope.mtimes M d.cZ)]

/-- `conZonotope.quadMap`: `Q` an array of `n × n` matrices. -/
def handleConZonoQuadMap (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "quadMap" req ["cZ", "Q"]
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let ⟨_, Q⟩ ← parseSquareList dops.readExact d.n (← field req "Q")
  pure [aux_set dops "cZ" (ConZonotope.quadMap Q d.cZ)]

/-- `conZonotope.quadMapTri`: CORA's `quadMap` on the stored factors, `ConZonotope.quadMapTri`. -/
def handleConZonoQuadMapTri (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "quadMapTri" req ["cZ", "Q"]
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let ⟨_, Q⟩ ← parseSquareList dops.readExact d.n (← field req "Q")
  pure [aux_set dops "cZ" (ConZonotope.quadMapTri Q d.cZ)]

/-- `conZonotope.cubMap`: `T` an array of arrays of `n × n` matrices. -/
def handleConZonoCubMap (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "cubMap" req ["cZ", "T"]
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let ⟨_, T⟩ ← parseTensor dops.readExact d.n (← field req "T")
  pure [aux_set dops "cZ" (ConZonotope.cubMap T d.cZ)]

/-- `conZonotope.cubMapMerged`: the cubic map with one generator per monomial. -/
def handleConZonoCubMapMerged (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "cubMapMerged" req ["cZ", "T"]
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let ⟨_, T⟩ ← parseTensor dops.readExact d.n (← field req "T")
  pure [aux_set dops "cZ" (ConZonotope.cubMapMerged T d.cZ)]

/-- `conZonotope.intersectStrip`: the strips `|C x - y| ≤ phi` at the gain `Lambda`. -/
def handleConZonoIntersectStrip (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "intersectStrip" req ["cZ", "C", "phi", "y", "Lambda"]
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let ⟨s, C⟩ ← parseMatColsFixed dops.readExact d.n (← field req "C")
  let φ ← parseVecFixed dops.readExact s (← field req "phi")
  let y ← parseVecFixed dops.readExact s (← field req "y")
  let ⟨r, Λ⟩ ← parseMatColsFixed dops.readExact s (← field req "Lambda")
  if h : r = d.n then
    pure [aux_set dops "cZ" (ConZonotope.intersectStrip d.cZ C φ y (h ▸ Λ))]
  else throw s!"intersectStrip: `Lambda` has {r} rows, expected {d.n}"

/-- `conZonotope.intersectHPolytope`: the points of `cZ` in the halfspace polytope `P`, its rows as
constraints on the factors, `ConZonotope.intersectHPolytope`. -/
def handleConZonoIntersectHPolytope (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "intersectHPolytope" req ["cZ", "P"]
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let P ← parseHPolytopeFixed dops.readExact d.n (← field req "P")
  pure [aux_set dops "cZ" (d.cZ.intersectHPolytope P)]

/-- `conZonotope.intersectHPolytopeFactors`: the same points, an inequality with a factor of its
own, `ConZonotope.intersectHPolytopeFactors`; `isEmpty` and no `cZ` if proved to be none. -/
def handleConZonoIntersectHPolytopeFactors (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "intersectHPolytopeFactors" req ["cZ", "P"]
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let P ← parseHPolytopeFixed dops.readExact d.n (← field req "P")
  match d.cZ.intersectHPolytopeFactors P with
  | none => pure [("isEmpty", Json.bool true)]
  | some R => pure [("isEmpty", Json.bool false), aux_set dops "cZ" R]

/-- `conZonotope.supportFunc`: the upper bound of `dir · x`, `ConZonotope.boundDot`. -/
def handleConZonoSupportFunc (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "supportFunc" req ["cZ", "dir", "type", "lambda", "mu"]
  checkStrOption "supportFunc" req "type" "upper"
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let a ← parseVecFixed dops.readExact d.n (← field req "dir")
  if (fieldOpt req "lambda").isNone && (fieldOpt req "mu").isNone then
    return ← valueScalar dops.showExact (d.cZ.boundDot (c := rowFunctional a) a fun _ => rfl).val
  -- the weights given, zero where only one kind is
  let weights (name : String) (k : Nat) : Except String (Vec 𝕋 k) := match fieldOpt req name with
    | none => pure fun _ => FloatOps.zero
    | some j => parseVecFixed dops.readExact k j
  let l ← weights "lambda" d.cZ.P.me
  let mu ← weights "mu" d.cZ.P.m
  valueScalar dops.showExact
    (d.cZ.boundDotDual (c := rowFunctional a) a (fun _ => rfl) mu l).val

/-- `conZonotope.reduce`: `order` the target order, `method` `girard`. -/
def handleConZonoReduce (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reduce" req ["cZ", "order", "method"]
  checkStrOption "reduce" req "method" "girard"
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  pure [aux_set dops "cZ" (ConZonotope.reduce d.cZ (← natField req "order"))]

/-- `conZonotope.split`: halves along coordinate `dim`, of the set's box or of the box `I`. -/
def handleConZonoSplit (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "split" req ["cZ", "dim", "I"]
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let j ← indexField req "dim" d.n
  let (a, b) ← match fieldOpt req "I" with
    | none => pure (ConZonotope.split d.cZ j)
    | some ij => do
      let I ← parseIntervalVecFixed dops.readExact d.n ij
      pure (ConZonotope.splitWith d.cZ I j)
  pure [aux_set dops "cZ1" a, aux_set dops "cZ2" b]

/-- `conZonotope.rescale`: `ConZonotope.rescale` at the factor ranges `[xiL, xiU]` (CORA's linear
programs or Gauss-Jordan find them; `h` entries each). -/
def handleConZonoRescale (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "rescale" req ["cZ", "xiL", "xiU"]
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let ξL ← parseVecFixed dops.readExact d.cZ.h (← field req "xiL")
  let ξU ← parseVecFixed dops.readExact d.cZ.h (← field req "xiU")
  pure [aux_set dops "cZ" (ConZonotope.rescale d.cZ ξL ξU)]

/-- `conZonotope.ksiIterative`: CORA.cpp's ranges of `rescale(cZ, 'iter')`, `p` constraints `A`
(row by row) and `b` on `m` factors at the machine epsilon `eps`: the order of the factors, the
eliminated `[A b]` and the ranges, or `empty`. -/
def handleConZonoKsiIterative (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "ksiIterative" req ["p", "m", "A", "b", "eps"]
  if dops.guaranteed then
    throw s!"ksiIterative: not served at the guaranteed dtype `{dops.label}`: the elimination \
      branches on rounded values; use dtype `nearest`"
  let p ← natField req "p"
  let m ← natField req "m"
  -- the lists of scalars, row by row
  let read := fun (name : String) (k : ℕ) => do
    let xs ← match (← field req name).getArr? with
      | .ok xs => pure xs
      | .error _ => throw s!"ksiIterative: `{name}` must be an array"
    if xs.size ≠ k then throw s!"ksiIterative: `{name}` needs {k} entries"
    xs.mapM fun x => do dops.readExact name (← scalarField (Json.mkObj [(name, x)]) name)
  let A ← read "A" (p * m)
  let b ← read "b" p
  let eps ← dops.readExact "eps" (← scalarField req "eps")
  let toJ := fun (xs : Array 𝕋) => Json.arr (xs.map fun x => Json.str (dops.showExact x))
  match ConZonotope.ksiIterativeFloat p m A b eps with
  | some (order, M, lo, hi) =>
    pure [("empty", Json.bool false), ("order", Json.arr (order.map Lean.toJson)), ("M", toJ M),
      ("lo", toJ lo), ("hi", toJ hi)]
  | none => pure [("empty", Json.bool true)]

/-- `conZonotope.rescaleIter`: the set at proven ranges of its factors,
`ConZonotope.rescaleIterFloat` at the machine epsilon `eps`, or `empty`. -/
def handleConZonoRescaleIter (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "rescaleIter" req ["cZ", "eps"]
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let eps ← dops.readExact "eps" (← scalarField req "eps")
  match ConZonotope.rescaleIterFloat d.cZ eps with
  | some R => pure [("empty", Json.bool false), aux_set dops "cZ" R]
  | none => pure [("empty", Json.bool true)]

/-- `conZonotope.enclose`: CORA's `enclose(cZ, M, cZ2)`, `ContSet.enclose` at the float
instances. -/
def handleConZonoEnclose (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "enclose" req ["cZ", "M", "cZ2"]
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let c2 ← parseConZonotopeFixed dops.readExact d.n (← field req "cZ2")
  let ⟨r, M⟩ ← parseMatColsFixed dops.readExact d.n (← field req "M")
  if h : r = d.n then
    pure [aux_set dops "cZ" (ContSet.enclose (𝕋 := 𝕋) (S := fun k => ConZonotope 𝕋 (Vec 𝕋 k)) d.cZ
      (h ▸ M) c2)]
  else throw s!"enclose: `M` has {r} rows, expected {d.n}"

/-- `conZonotope.encloseShared`: CORA's `enclose(cZ, cZ2)` of a set and its image,
`ConZonotope.encloseShared`, the operand with the more generators first. -/
def handleConZonoEncloseShared (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "encloseShared" req ["cZ", "cZ2"]
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let c2 ← parseConZonotopeFixed dops.readExact d.n (← field req "cZ2")
  let out (L S : ConZonotope 𝕋 (Vec 𝕋 d.n)) : Resp := do
    if hk : S.h ≤ L.h then
      if hq : d.cZ.P.me = S.P.me then
        pure [aux_set dops "cZ" (ConZonotope.encloseShared ⟨L.h, L.c, L.G, L.I_error⟩
          ⟨S.h, S.c, S.G, S.I_error⟩ hk (fun r j => S.P.Ae r j) (hq ▸ d.cZ.P.be))]
      else throw "encloseShared: the two sets differ in their constraints"
    else throw "encloseShared: the second operand has the more generators"
  if c2.h ≤ d.cZ.h then out d.cZ c2 else out c2 d.cZ

/-- `conZonotope.vertices`: the corners of the bounding box, `ConZonotope.vPolytopeBox`. -/
def handleConZonoVertices (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "vertices" req ["cZ"]
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let P := ConZonotope.vPolytopeBox d.cZ
  pure [("V", printMat dops.showExact (fun (i : Fin d.n) (l : Fin P.k) => P.V l i)),
    ("E", printIntervalVec dops.showExact P.I_error)]

/-- The certificate of `contains` and `isFullDim`: `H`, a right inverse of `G` (default
`Zonotope.rightInvCandidate`), and `beta0`, a coefficient point (default `0`). -/
private def aux_certificate (dops : DtypeOps 𝕋) (req : Json) {n : Nat}
    (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) : Except String (Mat 𝕋 cZ.h n × Vec 𝕋 cZ.h) := do
  let H ← match fieldOpt req "H" with
    | none =>
      let tab := tableOf (Zonotope.rightInvCandidate fun (i : Fin n) (l : Fin cZ.h) => cZ.G l i)
      pure fun j i => tableGet FloatOps.zero tab j i
    | some hj =>
      let ⟨r, Hm⟩ ← parseMatColsFixed dops.readExact n hj
      if h : r = cZ.h then pure (h ▸ Hm)
      else throw s!"`H` has {r} rows, the constrained zonotope has {cZ.h} generators"
  let β ← match fieldOpt req "beta0" with
    | none => pure (fun (_ : Fin cZ.h) => (FloatOps.zero : 𝕋))
    | some bj => parseVecFixed dops.readExact cZ.h bj
  pure (H, β)

/-- `conZonotope.isFullDim`: `ConZonotope.isFullDim` at the certificate; `true` proves an interior
point. -/
def handleConZonoIsFullDim (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "isFullDim" req ["cZ", "tol", "H", "beta0"]
  checkTol "isFullDim" req
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let (H, β) ← aux_certificate dops req d.cZ
  valueBool (ConZonotope.isFullDim d.cZ H β)

/-- `conZonotope.contains`: `ConZonotope.containsPoint` for the column `point`; `true` proves the
point inside. A zonotope or a box as the second operand has no float definition. -/
def handleConZonoContains (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "contains" req ["cZ", "point", "tol", "H", "beta0"]
  checkTol "contains" req
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  let p ← parseVecFixed dops.readExact d.n (← field req "point")
  let (H, β) ← aux_certificate dops req d.cZ
  pure [("contains", Json.bool (ConZonotope.containsPoint d.cZ H β p))]

/-- `conZonotope.fourierMotzkinBounds`: one pass on `C x <= d` from the box `B`, or `k` passes
from the unit box, in the `order` `"coralean"` (default) or `"cora"` of a row's sums. The first
step of CORA's `approximateBoundsWithGPU`; `I`. -/
def handleConZonoFourierMotzkin (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "fourierMotzkinBounds" req ["C", "d", "B", "k", "order"]
  let dm ← parseMatDyn dops.readExact (← field req "C")
  let d ← parseVecFixed dops.readExact dm.r (← field req "d")
  let cut : ConZonotope.HalfspaceCut 𝕋 dm.c ← match fieldOpt req "order" with
    | none | some (.str "coralean") => pure Interval.contractHalfspace
    | some (.str "cora") => pure Interval.contractHalfspaceRowSum
    | some _ => throw "fourierMotzkinBounds: `order` must be cora or coralean"
  let I ← match fieldOpt req "B", fieldOpt req "k" with
    | some bj, none =>
      let B ← parseIntervalVecFixed dops.readExact dm.c bj
      pure (ConZonotope.fourierMotzkinPass cut (List.finRange dm.r) dm.M d B)
    | none, some _ => pure (ConZonotope.fourierMotzkinPasses cut dm.M d (← natField req "k"))
    | _, _ => throw "fourierMotzkinBounds: give exactly one of `B` (one pass) and `k` (passes)"
  pure [("I", printIntervalVec dops.showExact I)]

/-- `conZonotope.dualBound`: `ConZonotope.dualBound`, the weak-duality lower bound of `w' beta` over
`beta` in `[-1, 1]^q` with `C beta <= d` at the multipliers `lambda` (clamped at zero), at least the
box's `-|w|_1`; `h`. CORA.cpp's dual certificate (`priv_dual_lower`). -/
def handleConZonoDualBound (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "dualBound" req ["C", "d", "w", "lambda"]
  let dm ← parseMatDyn dops.readExact (← field req "C")
  let d ← parseVecFixed dops.readExact dm.r (← field req "d")
  let w ← parseVecFixed dops.readExact dm.c (← field req "w")
  let lam ← parseVecFixed dops.readExact dm.r (← field req "lambda")
  pure [("h", Json.str (dops.showExact (ConZonotope.dualBound dm.M d w lam)))]

/-- `conZonotope.intervalTight`: `ConZonotope.intervalTight`, the box of `c + G beta + E` with the
factors bounded by `k` Fourier-Motzkin passes on the constraint; `I`. CORA's `interval` bounds
them by linear programs. -/
def handleConZonoIntervalTight (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "intervalTight" req ["cZ", "k"]
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  pure [("I", printIntervalVec dops.showExact
    (ConZonotope.intervalTight (← natField req "k") d.cZ))]

/-- The multipliers of one end in a request: `{"y": .., "zu": .., "zl": ..}`, three column vectors
of lengths `m`, `me`, `me`; the simplex's proposal where the end is not given. -/
private def aux_certEnd (dops : DtypeOps 𝕋) {n : Nat} (cZ : ConZonotope 𝕋 (Vec 𝕋 n))
    (dflt : ConZonotope.CertWeights cZ) (j : Option Json) :
    Except String (ConZonotope.CertWeights cZ) := do
  match j with
  | none => pure dflt
  | some j =>
    checkFields "intervalCert multipliers" j ["y", "zu", "zl"]
    pure (← parseVecFixed dops.readExact cZ.P.m (← field j "y"),
      ← parseVecFixed dops.readExact cZ.P.me (← field j "zu"),
      ← parseVecFixed dops.readExact cZ.P.me (← field j "zl"))

/-- A multipliers triple, printed. -/
private def aux_printCert (dops : DtypeOps 𝕋) {n : Nat} {cZ : ConZonotope 𝕋 (Vec 𝕋 n)}
    (w : ConZonotope.CertWeights cZ) : Json :=
  Json.mkObj [("y", printVec dops.showExact w.1), ("zu", printVec dops.showExact w.2.1),
    ("zl", printVec dops.showExact w.2.2)]

/-- `conZonotope.intervalCert`: `ConZonotope.intervalCertWith`, the box of `c + G beta + E` from the
multipliers `y` (module docstring); `I`, and `weights`, the multipliers used. -/
def handleConZonoIntervalCert (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "intervalCert" req ["cZ", "y"]
  let d ← parseConZonotope dops.readExact (← field req "cZ")
  -- one request entry per coordinate, empty where `y` is not given
  let ys ← match fieldOpt req "y" with
    | none => pure (Array.replicate d.n Json.null)
    | some _ => do
      let a ← arrField req "y"
      if a.size ≠ d.n then throw s!"`y` has {a.size} entries, the set has {d.n} coordinates"
      pure a
  -- the multipliers of both ends of every coordinate: the request's, else the simplex's
  let ws ← (List.finRange d.n).toArray.mapM fun i => do
    let e := ys.getD i.val Json.null
    checkFields "intervalCert" e ["up", "lo"]
    pure (← aux_certEnd dops d.cZ (d.cZ.certUp i) (fieldOpt e "up"),
      ← aux_certEnd dops d.cZ (d.cZ.certLo i) (fieldOpt e "lo"))
  -- the box at those multipliers (zero weights stand in for an index that cannot occur)
  let zeroW : ConZonotope.CertWeights d.cZ :=
    (fun _ => FloatOps.zero, fun _ => FloatOps.zero, fun _ => FloatOps.zero)
  let w := fun (i : Fin d.n) => ws.getD i.val (zeroW, zeroW)
  pure [("I", printIntervalVec dops.showExact (d.cZ.intervalCertWith (fun i => (w i).1)
      fun i => (w i).2)),
    ("weights", Json.arr (ws.map fun (u, l) =>
      Json.mkObj [("up", aux_printCert dops u), ("lo", aux_printCert dops l)]))]

/-- Every op of this file, without the `conZonotope.` prefix. -/
def conZonotopeOpNames : List String :=
  [ "and", "build", "cartProd", "compact", "conIntersect", "contains", "convHull", "cubMap",
    "cubMapMerged", "dim", "dualBound", "empty", "enclose", "encloseShared",
    "fourierMotzkinBounds", "intersectHPolytope",
    "intersectHPolytopeFactors", "intersectStrip", "isBounded",
    "isFullDim", "isIntersecting", "isequal", "ksiIterative", "lift", "minkDiffV", "mtimes",
    "origin", "plus", "project",
    "quadMap", "quadMapTri", "reduce", "representsa", "rescale", "rescaleIter", "split",
    "supportFunc", "vertices",
    "zonotope", "interval", "intervalCert", "intervalTight", "zonoBundle" ]

/-- `op` of `conZonotope.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleConZonotopeOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "and" => some (aux_binary op dops req fun a b => ConZonotope.intersection a b)
  | "cartProd" => some (handleConZonoCartProd dops req)
  | "compact" => some (do
      checkStrOption op req "method" "zeros"
      checkTol op req
      aux_unary op dops req ["method", "tol"] fun cZ => ConZonotope.compact cZ)
  | "conIntersect" => some (handleConZonoConIntersect dops req)
  | "contains" => some (handleConZonoContains dops req)
  | "convHull" => some (aux_binary op dops req fun a b => ConZonotope.linComb a b)
  -- the arms from `cubMap` on
  | "cubMap" => some (handleConZonoCubMap dops req)
  | "cubMapMerged" => some (handleConZonoCubMapMerged dops req)
  | "dim" => some (do
      checkFields op req ["cZ"]
      let d ← parseConZonotope dops.readExact (← field req "cZ")
      pure [("value", Lean.toJson d.n)])
  | "dualBound" => some (handleConZonoDualBound dops req)
  -- the sets without an operand, then the enclosures
  | "empty" => some (do
      checkFields op req ["n"]
      pure [aux_set dops "cZ" (ConZonotope.empty (𝕋 := 𝕋) (← natField req "n"))])
  | "enclose" => some (handleConZonoEnclose dops req)
  | "encloseShared" => some (handleConZonoEncloseShared dops req)
  | "fourierMotzkinBounds" => some (handleConZonoFourierMotzkin dops req)
  | "intersectHPolytope" => some (handleConZonoIntersectHPolytope dops req)
  | "intersectHPolytopeFactors" => some (handleConZonoIntersectHPolytopeFactors dops req)
  | "intersectStrip" => some (handleConZonoIntersectStrip dops req)
  | "isBounded" => some (do
      checkFields op req ["cZ", "tol"]
      checkTol op req
      valueBool true)
  | "isFullDim" => some (handleConZonoIsFullDim dops req)
  | "minkDiffV" => some (handleConZonoMinkDiffV dops req)
  -- the arms from `isIntersecting` on
  | "isIntersecting" => some (do
      checkFields op req ["cZ", "cZ2", "tol", "type"]
      checkTol op req
      let ⟨_, a, b⟩ ← aux_pair dops req
      pure [("disjoint", Json.bool (ConZonotope.isDisjointLP a b))])
  | "isequal" => some (do
      checkFields op req ["cZ", "cZ2", "tol"]
      checkTol op req
      let ⟨_, a, b⟩ ← aux_pair dops req
      valueBool (ConZonotope.isequal a b))
  -- the arms from `lift` on
  | "lift" => some (do
      checkFields op req ["cZ", "N", "dims"]
      let d ← parseConZonotope dops.readExact (← field req "cZ")
      let e ← liftPerm req d.n
      pure [aux_set dops "cZ" (ConZonotope.reindex e.symm d.cZ)])
  -- the constructed set and its image under `M`
  | "build" => some (do
      checkFields op req ["cZ", "M"]
      let d ← parseConZonotope dops.readExact (← field req "cZ")
      let ⟨_, M⟩ ← parseMatColsFixed dops.readExact d.n (← field req "M")
      pure [aux_set dops "cZ" d.cZ, aux_set dops "image" (ConZonotope.mtimes M d.cZ)])
  | "mtimes" => some (handleConZonoMtimes dops req)
  | "origin" => some (do
      checkFields op req ["n"]
      pure [aux_set dops "cZ" (ConZonotope.origin (𝕋 := 𝕋) (← natField req "n"))])
  | "plus" => some (aux_binary op dops req fun a b => ConZonotope.plus a b)
  -- the arms from `project` on
  | "project" => some (do
      checkFields op req ["cZ", "dims"]
      let d ← parseConZonotope dops.readExact (← field req "cZ")
      let ⟨_, dims⟩ ← indexArrField req "dims" d.n
      pure [aux_set dops "cZ" (ConZonotope.project d.cZ dims)])
  | "quadMap" => some (handleConZonoQuadMap dops req)
  -- CORA's generators, the constraints on the linear terms
  | "quadMapTri" => some (handleConZonoQuadMapTri dops req)
  | "reduce" => some (handleConZonoReduce dops req)
  | "rescale" => some (handleConZonoRescale dops req)
  | "ksiIterative" => some (handleConZonoKsiIterative dops req)
  | "rescaleIter" => some (handleConZonoRescaleIter dops req)
  | "representsa" => some (do
      checkFields op req ["cZ", "type", "tol"]
      checkTol op req
      checkStrOption op req "type" "emptySet"
      let d ← parseConZonotope dops.readExact (← field req "cZ")
      valueBool (ConZonotope.representsa_emptySet d.cZ))
  -- the arms from `split` on
  | "split" => some (handleConZonoSplit dops req)
  | "intervalTight" => some (handleConZonoIntervalTight dops req)
  | "intervalCert" => some (handleConZonoIntervalCert dops req)
  | "supportFunc" => some (handleConZonoSupportFunc dops req)
  | "vertices" => some (handleConZonoVertices dops req)
  -- the conversions: drop the constraints, the bounding box, a bundle of one
  | "zonotope" | "interval" | "zonoBundle" => some (do
      checkFields op req ["cZ"]
      let d ← parseConZonotope dops.readExact (← field req "cZ")
      match op with
      | "zonotope" => pure [("Z", printZonotope dops.showExact (ConZonotope.zonotope d.cZ))]
      | "interval" => pure [("I", printIntervalVec dops.showExact (ConZonotope.interval d.cZ))]
      | _ => pure [("zB", printZonoBundle dops.showExact (ConZonotope.zonoBundle d.cZ))])
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
