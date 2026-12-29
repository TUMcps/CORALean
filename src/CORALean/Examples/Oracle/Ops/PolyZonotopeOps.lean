import CORALean.ContSet.PolyZonotope.Float.Operations.ContainsPointApprox
import CORALean.ContSet.PolyZonotope.Float.Operations.ContainsSetApprox
import CORALean.ContSet.PolyZonotope.Float.Operations.InnerApprox
import CORALean.ContSet.Zonotope.Float.Operations.BasisInverse
import CORALean.ContSet.PolyZonotope.Float.Operations.IsIntersectingHPolytope
import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope
import CORALean.ContSet.Conversion.Float.Operations.PolyZonotope_to_ZonotopeFold
import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_PolyZonotope
import CORALean.ContSet.Conversion.Float.Theorems.PolyZonotopeZonotopeFoldContains
import CORALean.ContSet.PolyZonotope.Float.Instances
import CORALean.ContSet.PolyZonotope.Real.Operations.IsZonotopeExponents
import CORALean.ContSet.PolyZonotope.Float.Operations.CartProd
import CORALean.ContSet.PolyZonotope.Float.Operations.Construct
import CORALean.ContSet.PolyZonotope.Float.Operations.CompactCora
import CORALean.ContSet.PolyZonotope.Float.Theorems.CompactCoraOuter
import CORALean.ContSet.PolyZonotope.Float.Operations.ExactPlus
import CORALean.ContSet.PolyZonotope.Float.Operations.QuadMapCora
import CORALean.ContSet.PolyZonotope.Float.Theorems.QuadMapCoraOuter
import CORALean.ContSet.PolyZonotope.Float.Operations.SplitLongest
import CORALean.ContSet.PolyZonotope.Float.Theorems.SplitLongestOuter
import CORALean.ContSet.PolyZonotope.Float.Theorems.CartProdExact
import CORALean.ContSet.PolyZonotope.Float.Theorems.ExactPlusOuter
import CORALean.ContSet.PolyZonotope.Float.Theorems.ConstructOuter
import CORALean.ContSet.PolyZonotope.Float.Operations.EncloseShared
import CORALean.ContSet.PolyZonotope.Float.Operations.EvalPowers
import CORALean.ContSet.PolyZonotope.Float.Theorems.EvalPowersOuter
import CORALean.ContSet.PolyZonotope.Float.Operations.ReduceCora
import CORALean.ContSet.PolyZonotope.Float.Theorems.EncloseSharedOuter
import CORALean.ContSet.PolyZonotope.Float.Operations.Mtimes
import CORALean.ContSet.PolyZonotope.Float.Operations.OfZonotope
import CORALean.ContSet.PolyZonotope.Float.Operations.Plus
import CORALean.ContSet.PolyZonotope.Float.Operations.Project
import CORALean.Examples.Oracle.Ops.PolyZonotopeCodec
import CORALean.Examples.Oracle.Ops.PolyZonotopeHash
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.ContSet.Zonotope.Float.Instances
import CORALean.ContSet.PolyZonotope.Float.Theorems.SubsOuter
import CORALean.ContSet.PolyZonotope.Float.Theorems.StackOuter
import CORALean.ContSet.PolyZonotope.Float.Theorems.FoldConstantsOuter
import CORALean.ContSet.PolyZonotope.Float.Theorems.RmUnusedOuter
import CORALean.ContSet.PolyZonotope.Float.Operations.Subs
import CORALean.ContSet.PolyZonotope.Float.Operations.Stack
import CORALean.ContSet.PolyZonotope.Float.Operations.FoldConstants
import CORALean.ContSet.PolyZonotope.Float.Operations.RmUnused

/-!
# The polynomial-zonotope ops: CORA's `polyZonotope` methods

Adapters over the float definitions `references/coverage/contSet/polyZonotope.md` links. A set is
`{"c","G","GI","Exp","E","id"}` (`PolyZonotopeCodec.lean`; identifiers `1..p` where none; `Exp` is
`p × h`). Served: `constructor` (CORA's `polyZonotope(c, G, GI, E, id)`: zero generators go, equal
exponent columns are added in the order of CORA's hash), `plus` (`Q`, `Z`, a box `I` or a point
`v`), `mtimes` (`M`), `zonotope`, `interval`, `dim`, `evalPowers` (`coeffs` a row per coordinate,
lowest degree first), `center`, `cartProd` (`Z`), `exactPlus`, `isIntersecting` (`S`, `'approx'`),
`splitDepFactor` (`factor`, an identifier), `splitLongestGen`, `quadMap` (`Q`, matrices),
`zonotope.polyZonotope`, `interval.polyZonotope`; indices and identifiers are CORA's.

## Inputs
* none

## Output
* the names of the ops served, or the response fields of an op
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.5
-- Written:       13-November-2026
-- Last update:   20-November-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A polynomial zonotope of the dimension read off the request, with its identifiers. -/
private structure DynPolyZonotope (𝕋 : Type) [FloatOps 𝕋] where
  n : Nat
  pZ : PolyZonotope (Vec 𝕋 n)
  id : Array Nat


/-- The set `j` and its identifiers (`1..p` where none are given). -/
private def aux_parse (dops : DtypeOps 𝕋) (j : Json) : Except String (DynPolyZonotope 𝕋) := do
  let ⟨n, _⟩ ← parseVecDyn dops.readExact (← field j "c")
  let pZ ← parsePolyZonotopeFixed dops.readExact n j
  pure ⟨n, pZ, ← parsePolyZonotopeIds pZ j⟩

/-- The generators of `Z` that are not zero (CORA's `zonotope(I)` drops the zero radii). -/
private def aux_zonoDropZero {n : Nat} (Z : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  let ks : Array (Fin Z.h) := (Array.ofFn id).filter fun l =>
    !((List.finRange n).all fun i => FloatOps.le (Z.G l i) FloatOps.zero &&
      FloatOps.le FloatOps.zero (Z.G l i))
  { Z with h := ks.size, G := fun j => Z.G (ks[j.val]'j.isLt) }

/-- The polynomial zonotope of a zonotope (CORA's `polyZonotope(Z)`): the identity exponents,
then the constructor. -/
private def aux_ofZonotope {n : Nat} (Z : Zonotope (Vec 𝕋 n)) : PolyZonotope (Vec 𝕋 n) :=
  Z.polyZonotope.construct (hashedColumnOrder #[])


/-- `P + Z` for a zonotope `Z` (independent generators), as the response. -/
private def aux_plusZ (dops : DtypeOps 𝕋) (d : DynPolyZonotope 𝕋) (z : Zonotope (Vec 𝕋 d.n)) :
    List (String × Json) :=
  [("P", printPolyZonotopeIds dops.showExact (d.pZ.plus (Zonotope.ofIndep z)).materialise d.id)]

/-- A count with a default and an upper limit, which bounds the work. -/
private def aux_count (req : Json) (name : String) (dflt max : Nat) : Except String Nat := do
  let k ← match fieldOpt req name with
    | some _ => natField req name
    | none => pure dflt
  if max < k then throw s!"`{name}` is at most {max}"
  pure k

/-- `polyZonotope.contains`: CORA's `contains_(pZ, S, 'approx')` for a point or a polynomial
zonotope `S`; `true` proves it. The inverse is Gauss-Jordan's, a proposal the test checks. -/
private def aux_contains (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "contains" req ["P", "point", "S", "start", "iter", "fuel"]
  let d ← aux_parse dops (← field req "P")
  let iter ← aux_count req "iter" 10 100
  let inv : {k : ℕ} → Mat 𝕋 k k → Mat 𝕋 k k := fun M => Zonotope.basisInverse M
  match fieldOpt req "point", fieldOpt req "S" with
  | some pj, none => do
    let s ← parseVecFixed dops.readExact d.n pj
    -- the factor search starts at the center of the cube unless `start` is given
    let start ← match fieldOpt req "start" with
      | some v => parseVecFixed dops.readExact (d.pZ.p + d.pZ.q) v
      | none => pure fun _ => FloatOps.zero
    valueBool (d.pZ.containsPointApprox s start inv iter)
  | none, some sj => do
    let S ← parsePolyZonotopeFixed dops.readExact d.n sj
    -- a piece that is never proven is split in every round, so the work grows with `fuel`
    let fuel ← aux_count req "fuel" 4 10
    let cube : Interval (Vec 𝕋 (d.pZ.p + d.pZ.q)) :=
      ⟨fun _ => FloatOps.neg FloatOps.one, fun _ => FloatOps.one⟩
    valueBool (d.pZ.containsSetApprox S (fun _ => cube) inv iter fuel)
  | _, _ => throw "contains: needs exactly one of `point` and `S`"

/-- `polyZonotope.innerApprox`: zonotopes inside the set, at most `2 ^ depth` of them. -/
private def aux_innerApprox (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "innerApprox" req ["P", "tol", "iter", "depth"]
  let d ← aux_parse dops (← field req "P")
  let tol ← dops.readExact "tol" (← scalarField req "tol")
  let zs := d.pZ.innerApprox tol (fun M => Zonotope.basisInverse M)
    (← aux_count req "iter" 10 100) (← aux_count req "depth" 6 12)
  pure [("Z", Json.arr (zs.toArray.map (printZonotope dops.showExact)))]

/-- The exponent matrix as rows of columns. -/
private def aux_rows {n : Nat} (P : PolyZonotope (Vec 𝕋 n)) : Array (Array Nat) :=
  Array.ofFn fun k : Fin P.p => Array.ofFn fun l : Fin P.h => P.E k l

/-- The dependent and independent generators that are not zero, in their order, the exponents
kept (CORA.cpp's constructor on columns it does not merge). -/
private def aux_dropZero {n : Nat} (P : PolyZonotope (Vec 𝕋 n)) : PolyZonotope (Vec 𝕋 n) :=
  let live : Array ℕ := ((List.finRange P.h).filter fun l =>
    !(List.finRange n).all fun i => FloatOps.le (P.G l i) FloatOps.zero &&
      FloatOps.le FloatOps.zero (P.G l i)).toArray.map Fin.val
  PolyZonotope.nonzeroIndepGens (P.pick live.size fun t => live[t.val]!)

/-- The two halves of a split through CORA's constructor, the zero independent generators
dropped. -/
private def aux_halves (dops : DtypeOps 𝕋) {n : Nat}
    (H : PolyZonotope (Vec 𝕋 n) × PolyZonotope (Vec 𝕋 n)) (ids : Array Nat) :
    List (String × Json) :=
  let out := fun P : PolyZonotope (Vec 𝕋 n) => printPolyZonotopeIds dops.showExact
    (PolyZonotope.nonzeroIndepGens (P.construct (hashedColumnOrder #[]))).materialise ids
  [("P1", out H.1), ("P2", out H.2)]

/-- Two sets over the union of their identifiers, sorted (CORA's `mergeExpMatrix`): the
exponent rows of each set placed at its identifiers, zero at the others. -/
private structure Aligned (𝕋 : Type) [FloatOps 𝕋] (n : Nat) where
  ids : Array Nat
  P : PolyZonotope (Vec 𝕋 n)
  Q : PolyZonotope (Vec 𝕋 n)
  hp : P.p = Q.p

/-- `P` and `Q` over the sorted union of the identifiers `idP` and `idQ`. -/
private def aux_align {n : Nat} (P Q : PolyZonotope (Vec 𝕋 n)) (idP idQ : Array Nat) :
    Aligned 𝕋 n :=
  let ids := (idP ++ idQ).qsort (· < ·) |>.toList.eraseDups.toArray
  let rowsP := aux_rows P
  let rowsQ := aux_rows Q
  let at' (rows : Array (Array Nat)) (idv : Array Nat) (id : Nat) (l : Nat) : Nat :=
    match idv.findIdx? (· == id) with
    | some r => (rows.getD r #[]).getD l 0
    | none => 0
  ⟨ids, { P with p := ids.size, E := fun k l => at' rowsP idP (ids[k.val]!) l.val },
    { Q with p := ids.size, E := fun k l => at' rowsQ idQ (ids[k.val]!) l.val }, rfl⟩

/-- CORA's `enclose(pZ, pZ2)` (`PolyZonotope.encloseShared`, `encloseShared_outer`), with the
identifiers of the result. -/
private def aux_enclose {n : Nat} (P Q : PolyZonotope (Vec 𝕋 n)) (idP idQ : Array Nat) :
    Except String (PolyZonotope (Vec 𝕋 n) × Array Nat) := do
  -- equal identifiers and exponents: enclose over the common factors; otherwise pad to the union
  if idP == idQ && aux_rows P == aux_rows Q then
    if hh : Q.h = P.h then
      let ids := idP.push (idP.foldl max 0 + 1)
      pure ((P.encloseShared Q hh).construct (hashedColumnOrder #[]), ids)
    else throw "enclose: internal, the exponent matrices differ in size"
  else
    -- CORA adds the constant columns of both sets to the center; this pipeline does not
    if P.h > 0 && (List.finRange P.h).any (fun l => (List.finRange P.p).all fun k => P.E k l == 0)
        || Q.h > 0 &&
          (List.finRange Q.h).any (fun l => (List.finRange Q.p).all fun k => Q.E k l == 0)
    then throw "enclose: a set with a constant dependent generator and other identifiers is not \
      served (CORA folds the constant generators into the center, this pipeline does not)"
    -- the union of the identifiers, sorted; the rows of each set over it
    let ids := (idP ++ idQ).qsort (· < ·) |>.toList.eraseDups.toArray
    let rowsP := aux_rows P
    let rowsQ := aux_rows Q
    let at' (rows : Array (Array Nat)) (idv : Array Nat) (id : Nat) (l : Nat) : Nat :=
      match idv.findIdx? (· == id) with
      | some r => (rows.getD r #[]).getD l 0
      | none => 0
    let E' : Fin ids.size → Fin (P.h + Q.h) → Nat := fun k l =>
      if l.val < P.h then at' rowsP idP (ids[k.val]!) l.val
      else at' rowsQ idQ (ids[k.val]!) (l.val - P.h)
    let zero' : Vec 𝕋 n := fun _ => FloatOps.zero
    let P' : PolyZonotope (Vec 𝕋 n) :=
      { p := ids.size, h := P.h + Q.h, q := P.q, c := P.c, G := Fin.append P.G (fun _ => zero'),
        E := E', GI := P.GI, I_error := P.I_error }
    let Q' : PolyZonotope (Vec 𝕋 n) :=
      { p := ids.size, h := P.h + Q.h, q := Q.q, c := Q.c, G := Fin.append (fun _ => zero') Q.G,
        E := E', GI := Q.GI, I_error := Q.I_error }
    -- CORA has the new factor alone as the sum of two columns, the centers' difference
    let beta : Array Nat :=
      (Array.range (ids.size + 1)).map fun k => if k == ids.size then 1 else 0
    -- the padded sets as arrays (read often), and CORA's constructor again: a cancelled sum goes
    let merged := ((P'.materialise.encloseShared Q'.materialise rfl).construct
      (hashedColumnOrder #[beta])).materialise
    pure (merged.construct (hashedColumnOrder #[]), ids.push (ids.foldl max 0 + 1))

/-- Two sets of any dimensions, one above the other, over the union of their identifiers. -/
private def aux_stack (dops : DtypeOps 𝕋) (d e : DynPolyZonotope 𝕋) : String × Json :=
  let ids := (d.id ++ e.id).qsort (· < ·) |>.toList.eraseDups.toArray
  let at' (rows : Array (Array Nat)) (idv : Array Nat) (id : Nat) (l : Nat) : Nat :=
    match idv.findIdx? (· == id) with
    | some r => (rows.getD r #[]).getD l 0
    | none => 0
  let rowsP := aux_rows d.pZ
  let rowsQ := aux_rows e.pZ
  -- the exponent rows of both placed at the same factors
  let A : PolyZonotope (Vec 𝕋 d.n) :=
    { d.pZ with p := ids.size, E := fun k l => at' rowsP d.id (ids[k.val]!) l.val }
  let B : PolyZonotope (Vec 𝕋 e.n) :=
    { e.pZ with p := ids.size, E := fun k l => at' rowsQ e.id (ids[k.val]!) l.val }
  let R := PolyZonotope.nonzeroIndepGens
    ((A.stack B rfl).materialise.construct (hashedColumnOrder #[]))
  ("P", printPolyZonotopeIds dops.showExact R.materialise ids)

/-- `subs(pZ, pZin, idu)`: the factors `idu` of `d` replaced by the coordinates of `e`, which has
neither independent generators nor an error box; the factors are those kept, then the new ones. -/
private def aux_subs (dops : DtypeOps 𝕋) (d e : DynPolyZonotope 𝕋) (idu : Array Nat) : Resp := do
  if e.pZ.q ≠ 0 then throw "subs: the inner set must have no independent generators"
  if !(List.finRange e.n).all fun i => [e.pZ.I_error.inf i, e.pZ.I_error.sup i].all fun x =>
      FloatOps.le x FloatOps.zero && FloatOps.le FloatOps.zero x then
    throw "subs: the inner set must have no error box"
  if idu.toList.eraseDups.length ≠ idu.size then throw "subs: `idu` names a factor twice"
  -- the places of the replaced factors, one per coordinate of the inner set
  let ks ← idu.mapM fun i => match d.id.findIdx? (· == i) with
    | some k => if h : k < d.pZ.p then pure (⟨k, h⟩ : Fin d.pZ.p)
      else throw "subs: internal, the identifiers do not match the factors"
    | none => throw s!"subs: {i} is not an identifier of the set"
  if h : ks.size = e.n then
    -- the factors of the inner set that are kept ones of the outer set
    let share : Fin e.pZ.p → Option (Fin d.pZ.p) := fun j =>
      let id := e.id.getD j.val 0
      if idu.contains id then none else
        (List.finRange d.pZ.p).find? fun k => d.id.getD k.val 0 == id
    let R := (d.pZ.subs e.pZ (fun j => ks[j.val]'(by omega)) share).materialise
    -- the replaced factors and the second copies of the shared ones, whose rows are zero
    let gone : Finset (Fin R.p) := Finset.univ.filter fun k =>
      if k.val < d.pZ.p then idu.contains (d.id.getD k.val 0)
      else (List.finRange e.pZ.p).any fun j => j.val + d.pZ.p == k.val && (share j).isSome
    let ids := (List.finRange R.p).filterMap fun k => if k ∈ gone then none
      else (d.id ++ e.id)[k.val]?
    let M := ((R.rmUnused gone).materialise.construct (hashedColumnOrder #[])).materialise
    let out := PolyZonotope.nonzeroIndepGens M.foldConstants
    pure [("P", printPolyZonotopeIds dops.showExact out.materialise ids.toArray)]
  else throw s!"subs: {idu.size} factors for the {e.n} coordinates of the inner set"


/-- `isItsZonotope`: `Real.PolyZonotope.isZonotopeExponents` of the exponents, a list per dependent
generator with one entry per factor. -/
private def aux_isItsZonotope (req : Json) : Resp := do
  checkFields "isItsZonotope" req ["factors", "exponents"]
  let p ← natField req "factors"
  let columns ← (← arrField req "exponents").mapM fun c => do (← c.getArr?).mapM (·.getNat?)
  if columns.any (·.size ≠ p) then throw "isItsZonotope: one exponent per factor"
  let E : Fin p → Fin columns.size → ℕ := fun k i => (columns.getD i #[]).getD k 0
  pure [("value", Json.bool (Real.PolyZonotope.isZonotopeExponents E))]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every op of `polyZonotope.`, without the prefix. -/
def polyZonotopeOpNames : List String :=
  [ "constructor", "plus", "mtimes", "zonotope", "interval", "reduce", "enclose", "dim",
    "evalPowers", "center", "cartProd", "exactPlus",
    "isIntersecting", "splitDepFactor", "splitLongestGen", "quadMap", "project", "compact",
    "stack", "subs", "contains", "innerApprox", "isItsZonotope" ]

/-- `op` of `polyZonotope.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handlePolyZonotopeOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "contains" => some (aux_contains dops req)
  | "innerApprox" => some (aux_innerApprox dops req)
  | "isItsZonotope" => some (aux_isItsZonotope req)
  -- CORA's `polyZonotope(c, G, GI, E, id)`
  | "constructor" => some (do
    checkFields op req ["P"]
    let d ← aux_parse dops (← field req "P")
    let R := (d.pZ.construct (hashedColumnOrder #[])).materialise
    pure [("P", printPolyZonotopeIds dops.showExact R d.id)])
  | "dim" => some (do
    checkFields op req ["P"]
    let d ← aux_parse dops (← field req "P")
    pure [("value", Lean.toJson d.n)])
  -- `zonotope(pZ)`
  | "zonotope" => some (do
    checkFields op req ["P"]
    let d ← aux_parse dops (← field req "P")
    pure [("Z", printZonotope dops.showExact d.pZ.zonotopeFold)])
  | "interval" => some (do
    checkFields op req ["P"]
    let d ← aux_parse dops (← field req "P")
    pure [("I", printIntervalVec dops.showExact d.pZ.zonotopeFold.interval)])
  -- `reduce(pZ, 'girard', order)`
  | "reduce" => some (do
    checkFields op req ["P", "order", "method"]
    if let some m := fieldOpt req "method" then
      if m.getStr?.toOption != some "girard" then throw "reduce: `method` must be `girard`"
    let d ← aux_parse dops (← field req "P")
    let o ← natField req "order"
    if o = 0 then throw "reduce: the order must be at least 1"
    let (R, kept) := d.pZ.reduceCora o (hashedColumnOrder #[])
    let ids := usedPolyZonotopeIds d.pZ kept d.id
    if R.p ≠ ids.size then throw "reduce: the factors kept do not match the result (internal)"
    pure [("P", printPolyZonotopeIds dops.showExact R.materialise ids)])
  -- `enclose(pZ, pZ2)`
  | "enclose" => some (do
    checkFields op req ["P", "Q"]
    let d ← aux_parse dops (← field req "P")
    let e ← aux_parse dops (← field req "Q")
    if h : e.n = d.n then
      let Q : PolyZonotope (Vec 𝕋 d.n) := h ▸ e.pZ
      let (R, ids) ← aux_enclose d.pZ Q d.id e.id
      if R.p ≠ ids.size then throw "enclose: the identifiers do not match the factors (internal)"
      pure [("P", printPolyZonotopeIds dops.showExact R.materialise ids)]
    else throw s!"enclose: the sets differ in dimension, {d.n} and {e.n}")
  -- the polynomials `coeffs` (a row per coordinate) by the powers of each row
  | "evalPowers" => some (do
    checkFields op req ["P", "coeffs"]
    let d ← aux_parse dops (← field req "P")
    let ⟨K, C⟩ ← parseMatRowsFixed dops.readExact d.n (← field req "coeffs")
    if K = 0 then throw "evalPowers: `coeffs` needs at least one column"
    let R := (d.pZ.evalPowers (List.ofFn fun k i => C i k)).materialise
    pure [("P", printPolyZonotopeIds dops.showExact R d.id)])
  | "mtimes" => some (do
    checkFields op req ["M", "P"]
    let d ← aux_parse dops (← field req "P")
    let ⟨_, M⟩ ← parseMatColsFixed dops.readExact d.n (← field req "M")
    let R := (PolyZonotope.mtimes M d.pZ).materialise
    pure [("P", printPolyZonotopeIds dops.showExact R d.id)])
  -- CORA.cpp's `compact`: constants into the center, unused factors dropped, the constructor
  | "compact" => some (do
    checkFields op req ["P"]
    let d ← aux_parse dops (← field req "P")
    let F := d.pZ.foldConstants
    -- the identifiers of the factors some column still reads, in order
    let used := (Array.range F.p).filter fun k =>
      (List.range F.h).any fun l => if hk : k < F.p then
        if hl : l < F.h then F.E ⟨k, hk⟩ ⟨l, hl⟩ != 0 else false else false
    let ids := used.map fun k => d.id.getD k 0
    let R := (d.pZ.compactCora (hashedColumnOrder #[])).materialise
    pure [("P", printPolyZonotopeIds dops.showExact R ids)])
  -- the coordinates `dims`, selected without arithmetic
  | "project" => some (do
    checkFields op req ["P", "dims"]
    let d ← aux_parse dops (← field req "P")
    let ⟨_, dims⟩ ← indexArrField req "dims" d.n
    let R := (PolyZonotope.project d.pZ dims).materialise
    pure [("P", printPolyZonotopeIds dops.showExact R d.id)])
  -- `pZ + (Q | Z | I | v)`
  | "plus" => some (do
    checkFields op req ["P", "Q", "Z", "I", "v"]
    let d ← aux_parse dops (← field req "P")
    match fieldOpt req "Q", fieldOpt req "Z", fieldOpt req "I", fieldOpt req "v" with
    | some qj, none, none, none =>
      -- the factors of Q get the identifiers above those of P
      let e ← aux_parse dops qj
      if h : e.n = d.n then
        let Q : PolyZonotope (Vec 𝕋 d.n) := h ▸ e.pZ
        let shift := d.id.foldl max 0
        pure [("P", printPolyZonotopeIds dops.showExact (d.pZ.plus Q).materialise
          (d.id ++ e.id.map (shift + ·)))]
      else throw s!"plus: the sets differ in dimension, {d.n} and {e.n}"
    | none, some zj, none, none =>
      let z ← parseZonotopeFixed dops.readExact d.n zj
      pure (aux_plusZ dops d z)
    | none, none, some ij, none =>
      let b ← parseIntervalVecFixed dops.readExact d.n ij
      let z := aux_zonoDropZero (Interval.zonotope b)
      pure (aux_plusZ dops d z)
    | none, none, none, some vj =>
      -- a point is a zonotope without generators
      let v ← parseVecFixed dops.readExact d.n vj
      let z : Zonotope (Vec 𝕋 d.n) :=
        ⟨0, v, Fin.elim0, ⟨fun _ => FloatOps.zero, fun _ => FloatOps.zero⟩⟩
      pure (aux_plusZ dops d z)
    | _, _, _, _ => throw "plus: needs exactly one of `Q`, `Z`, `I` and `v`")
  -- `center(pZ)`, the field `c`
  | "center" => some (do
    checkFields op req ["P"]
    let d ← aux_parse dops (← field req "P")
    pure [("c", printVec dops.showExact d.pZ.center)])
  -- `cartProd(pZ, Z)`: the zonotope's generators independent, the factors the set's
  | "cartProd" => some (do
    checkFields op req ["P", "Z"]
    let d ← aux_parse dops (← field req "P")
    let z ← parseZonotope dops.readExact (← field req "Z")
    let R := aux_dropZero (d.pZ.cartProd (Zonotope.ofIndep z.Z))
    pure [("P", printPolyZonotopeIds dops.showExact R.materialise d.id)])
  -- `exactPlus(pZ, pZ2)`: both over the union of the identifiers, then CORA's constructor
  | "exactPlus" => some (do
    checkFields op req ["P", "Q"]
    let d ← aux_parse dops (← field req "P")
    let e ← aux_parse dops (← field req "Q")
    if h : e.n = d.n then
      let Q : PolyZonotope (Vec 𝕋 d.n) := h ▸ e.pZ
      let A := aux_align d.pZ Q d.id e.id
      let R := PolyZonotope.nonzeroIndepGens
        ((A.P.exactPlus A.Q A.hp).construct (hashedColumnOrder #[]))
      pure [("P", printPolyZonotopeIds dops.showExact R.materialise A.ids)]
    else throw s!"exactPlus: the sets differ in dimension, {d.n} and {e.n}")
  -- `stack(pZ, pZ2)`: one set above the other, the shared identifiers shared
  | "stack" => some (do
    checkFields op req ["P", "Q"]
    let d ← aux_parse dops (← field req "P")
    let e ← aux_parse dops (← field req "Q")
    pure [aux_stack dops d e])
  | "subs" => some (do
    checkFields op req ["P", "Q", "idu"]
    aux_subs dops (← aux_parse dops (← field req "P")) (← aux_parse dops (← field req "Q"))
      (← natArrField req "idu"))
  -- `isIntersecting_(pZ, S, 'approx')`: `false` proves the sets apart
  | "isIntersecting" => some (do
    checkFields op req ["P", "S", "tol"]
    let d ← aux_parse dops (← field req "P")
    let H ← parseHPolytopeFixed dops.readExact d.n (← field req "S")
    let tol ← match fieldOpt req "tol" with
      | none => pure FloatOps.zero
      | some _ => dops.readExact "tol" (← scalarField req "tol")
    pure [("value", Lean.toJson (d.pZ.isIntersectingHPolytope H tol))])
  -- `splitDepFactor(pZ, factor)` and `splitLongestGen(pZ)`: the halves `[0, 1]` and `[-1, 0]`
  | "splitDepFactor" => some (do
    checkFields op req ["P", "factor"]
    let d ← aux_parse dops (← field req "P")
    let id ← natField req "factor"
    match d.id.findIdx? (· == id) with
    | some r =>
      if h : r < d.pZ.p then
        pure (aux_halves dops (d.pZ.splitFactor ⟨r, h⟩) d.id)
      else throw "splitDepFactor: internal, the identifiers do not match the factors"
    | none => throw s!"splitDepFactor: {id} is not an identifier of the set")
  | "splitLongestGen" => some (do
    checkFields op req ["P"]
    let d ← aux_parse dops (← field req "P")
    match d.pZ.splitLongest with
    | some H => pure (aux_halves dops H d.id)
    | none => throw "splitLongestGen: the set has no dependent generator")
  -- `quadMap(pZ, Q)` as CORA.cpp computes it, the zero generators (a merged column too) dropped
  | "quadMap" => some (do
    checkFields op req ["P", "Q"]
    let d ← aux_parse dops (← field req "P")
    let qs ← (← arrField req "Q").mapM fun j => do
      let ⟨r, M⟩ ← parseMatColsFixed dops.readExact d.n j
      if h : r = d.n then pure (h ▸ M) else throw s!"quadMap: expected {d.n}×{d.n} matrices"
    let R := aux_dropZero
      (d.pZ.quadMapCora (m := qs.size) (fun k => qs[k]) (hashedColumnOrder #[]))
    pure [("P", printPolyZonotopeIds dops.showExact R.materialise d.id)])
  | _ => none

/-- `zonotope.polyZonotope`: `Z` as a polynomial zonotope of the identity exponents. -/
def handleZonotopePolyZonotope (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "polyZonotope" req ["Z"]
  let d ← parseZonotope dops.readExact (← field req "Z")
  let P := aux_ofZonotope d.Z
  pure [("P", printPolyZonotopeIds dops.showExact P.materialise
    ((Array.range d.Z.h).map (· + 1)))]

/-- `interval.polyZonotope`: `I` as a polynomial zonotope (CORA's `polyZonotope(I)`). -/
def handleIntervalPolyZonotope (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "polyZonotope" req ["I"]
  let b ← parseBox dops.readExact (← field req "I")
  let P := aux_ofZonotope (Interval.zonotope b.I)
  pure [("P", printPolyZonotopeIds dops.showExact P.materialise
    ((Array.range b.n).map (· + 1)))]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
