import CORALean.Specification.Operations.Basic
import CORALean.Examples.Oracle.Ops.ConPolyZonoOps
import CORALean.Examples.Oracle.Ops.IntervalOps
import CORALean.Examples.Oracle.Ops.PolyZonotopeCodec
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.Specification.Instances
import CORALean.Specification.Operations.InverseCells
import CORALean.Specification.Operations.BallInRows
import CORALean.Specification.Operations.Check
import CORALean.Examples.DockingPolytopeFloatSubsetSafe

/-!
# The specification ops: CORA's `specification/check` and the Docking polytope

`specification.check` is `Specification.check`: a specification is a `set` and a `kind`
(`safeSet`, `unsafeSet`, `invariant`) checked against the computed set `S`, a box `{"inf","sup"}`
or a halfspace polytope `{"A","b",...}`; `S` is a box `I` or a zonotope `Z`, against a polytope
also a set of another class. `value` is `true` where `Contains` (safe set, invariant) or
`IsDisjoint` (unsafe set) proves the requirement. `specification.dockingPolytope` is
`dockingPolytopeFloat`: for `N` sides, the mean motion `n` and the tuning `p`, `k` (ignored at
`nearest`) the polytope `P` inside the Docking safe set.

## Inputs
* `req` – request

## Output
* the kind, or the response fields
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       03-November-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The checked set of dimension `n`: a box `I`, a zonotope `Z` or a set of another class. -/
private inductive Probe (𝕋 : Type) [FloatOps 𝕋] (n : Nat) where
  | box : Interval (Vec 𝕋 n) → Probe 𝕋 n
  | zono : Zonotope (Vec 𝕋 n) → Probe 𝕋 n
  | poly : PolyZonotope (Vec 𝕋 n) → Probe 𝕋 n
  | conPoly : ConPolyZono 𝕋 (Vec 𝕋 n) → Probe 𝕋 n
  | conZono : ConZonotope 𝕋 (Vec 𝕋 n) → Probe 𝕋 n
  | bundle : ZonoBundle (Vec 𝕋 n) → Probe 𝕋 n
  | capsule : Capsule 𝕋 n → Probe 𝕋 n
  | ellipsoid : Ellipsoid 𝕋 n → Probe 𝕋 n
  | vertices : VPolytope (Vec 𝕋 n) → Probe 𝕋 n

/-- The checked set, exactly one of the fields. -/
private def aux_probe (dops : DtypeOps 𝕋) (req : Json) (n : Nat) : Except String (Probe 𝕋 n) := do
  let r := dops.readExact
  let given := ["I", "Z", "pZ", "cPZ", "cZ", "zB", "C", "E", "V"].filterMap fun k =>
    (fieldOpt req k).map fun j => (k, j)
  match given with
  | [("I", j)] => .box <$> parseIntervalVecFixed r n j
  | [("Z", j)] => .zono <$> parseZonotopeFixed r n j
  | [("pZ", j)] => .poly <$> parsePolyZonotopeFixed r n j
  | [("cPZ", j)] => .conPoly <$> parseConPolyZonoFixed dops n j
  | [("cZ", j)] => .conZono <$> parseConZonotopeFixed r n j
  | [("zB", j)] => .bundle <$> parseZonoBundleFixed r n j
  | [("C", j)] => .capsule <$> parseCapsuleFixed r n j
  | [("E", j)] => .ellipsoid <$> parseEllipsoidFixed r n j
  | [("V", j)] => .vertices <$> parseVPolytopeFixed r n j
  | _ => throw "check: needs exactly one of `I` (a box), `Z` (a zonotope), `pZ`, `cPZ`, `cZ`, \
      `zB`, `C`, `E` and `V`"


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The kind of a specification, by CORA's names. -/
def specKindField (req : Json) : Except String Specification.Kind := do
  match ← strField req "kind" with
  | "safeSet" => pure .safeSet
  | "unsafeSet" => pure .unsafeSet
  | "invariant" => pure .invariant
  | k => throw s!"check: `kind` must be safeSet, unsafeSet or invariant, not `{k}`"

/-- `specification.check`: `Specification.check` of the specification (`set`, `kind`) against the
box `I` or the zonotope `Z`, of a halfspace polytope against every class. -/
def handleSpecificationCheck (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "check" req ["set", "kind", "I", "Z", "pZ", "cPZ", "cZ", "zB", "C", "E", "V"]
  let kind ← specKindField req
  let sj ← field req "set"
  -- the specification's set is a halfspace polytope where it has `A`, else a box
  if (fieldOpt sj "A").isSome then
    let d ← parseHPolytope dops.readExact sj
    let spec : Specification (HPolytope 𝕋 (Vec 𝕋 d.n)) := ⟨d.P, kind⟩
    -- the instance of the class decides
    valueBool (match ← aux_probe dops req d.n with
      | .box I => Specification.check spec I
      | .zono Z => Specification.check spec Z
      | .poly pZ => Specification.check spec pZ
      | .conPoly cPZ => Specification.check spec cPZ
      | .conZono cZ => Specification.check spec cZ
      | .bundle zB => Specification.check spec zB
      | .capsule C => Specification.check spec C
      -- its set by a copy of the instance that compiles
      | .ellipsoid E => @Specification.check _ _ (Vec ℝ d.n) _ ⟨fun E => {x | x ∈ E.toSet}⟩
          containsPolytopeEllipsoid isDisjointPolytopeEllipsoid spec E
      | .vertices V => Specification.check spec V)
  else
    -- the box instances are generic over a family, fixed to `ℐ𝒱` here as in `interval.contains`
    let b ← parseBox dops.readExact sj
    match ← aux_probe dops req b.n with
    | .box I =>
      letI : Contains (Interval (Vec 𝕋 b.n)) (Interval (Vec 𝕋 b.n)) :=
        containsBoxOuter (S := ℐ𝒱[𝕋])
      letI : IsDisjoint (Interval (Vec 𝕋 b.n)) (Interval (Vec 𝕋 b.n)) :=
        isDisjointBoxOuter (S := ℐ𝒱[𝕋])
      valueBool (Specification.check (⟨b.I, kind⟩ : Specification _) I)
    | .zono Z => valueBool (Specification.check (⟨b.I, kind⟩ : Specification _) Z)
    | _ => throw "check: a box `set` is checked against `I` and `Z` only"

/-- The largest number of sides `specification.dockingPolytope` serves: the rows' angles cost a
number of additions that grows with the row. -/
def dockingMaxSides : Nat := 4096

/-- `specification.dockingPolytope`: `dockingPolytopeFloat p k N n`, the polytope `P` inside the
safe set of the Docking instance. -/
def handleSpecificationDockingPolytope (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "dockingPolytope" req ["N", "n", "p", "k"]
  let N ← natField req "N"
  if dockingMaxSides < N then
    throw s!"dockingPolytope: `N` is at most {dockingMaxSides}, not {N}"
  let n ← dops.readExact "n" (← scalarField req "n")
  let p ← natField req "p"
  let k ← natField req "k"
  pure [("P", printHPolytope dops.showExact (dockingPolytopeFloat p k N n))]

/-- The labels of the field `name`. -/
private def aux_labels (req : Json) (name : String) : Except String (List String) := do
  (← arrField req name).toList.mapM (·.getStr?)

/-- `specification.lists`: `add`, `isempty` and `splitLogic` of lists of labelled specifications,
those of logic with a label that begins with `logic`. -/
def handleSpecificationLists (req : Json) : Resp := do
  checkFields "lists" req ["first", "second"]
  let first ← aux_labels req "first"
  let second ← aux_labels req "second"
  let parts := Specification.splitLogic (fun label : String => label.startsWith "logic") first
  pure [("added", Lean.toJson (Specification.addList first second)),
    ("isempty", Json.bool (Specification.isemptyList first)),
    ("nonLogic", Lean.toJson parts.1), ("logic", Lean.toJson parts.2)]

/-- The largest count of cells `specification.inverse` serves: one row of every set per cell. -/
def inverseMaxCells : Nat := 4096

/-- `specification.inverse`: `inverseCells` of the unsafe `sets`, their halfspaces moved by
`eps`. -/
def handleSpecificationInverse (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "inverse" req ["sets", "eps", "n"]
  let n ← natField req "n"
  let eps ← dops.readExact "eps" (← scalarField req "eps")
  let sets ← (← arrField req "sets").toList.mapM fun j => do
    let P ← parseHPolytopeFixed dops.readExact n j
    if P.me ≠ 0 then throw "inverse: the sets have inequalities only"
    pure ((List.finRange P.m).map fun i => (P.A i, P.b i))
  if sets.length < 2 then throw "inverse: two unsafe sets or more"
  if inverseMaxCells < (sets.map List.length).prod then
    throw s!"inverse: at most {inverseMaxCells} cells"
  pure [("cells", Json.arr ((Specification.inverseCells eps sets).toArray.map fun cell =>
    let P : HPolytope 𝕋 (Vec 𝕋 n) := ⟨cell.length, fun i => (cell.get i).1,
      fun i => (cell.get i).2, 0, fun i => i.elim0, fun i => i.elim0, fun _ => FloatOps.zero,
      fun i => i.elim0, Interval.origin n⟩
    printHPolytope dops.showExact P))]

/-- `specification.robustness`: whether `ballInRows` accepts the value `v` of the point `x` in
the set, shrunk and widened by the factor `1 ∓ tol`. -/
def handleSpecificationRobustness (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "robustness" req ["set", "x", "v", "tol"]
  let ⟨n, x⟩ ← parseVecDyn dops.readExact (← field req "x")
  let P ← parseHPolytopeFixed dops.readExact n (← field req "set")
  if P.me ≠ 0 then throw "robustness: the set has inequalities only"
  let v ← dops.readExact "v" (← scalarField req "v")
  let tol ← dops.readExact "tol" (← scalarField req "tol")
  let r := ToRat.toRat v * (1 - ToRat.toRat tol)
  let R := ToRat.toRat v * (1 + ToRat.toRat tol)
  valueBool (ballInRows ((List.finRange P.m).map fun i => (P.A i, P.b i)) x r R)

/-- Every op of this file, without the `specification.` prefix. -/
def specificationOpNames : List String :=
  [ "check", "dockingPolytope", "inverse", "lists", "robustness" ]

/-- `op` of `specification.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleSpecificationOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "check" => some (handleSpecificationCheck dops req)
  | "lists" => some (handleSpecificationLists req)
  | "inverse" => some (handleSpecificationInverse dops req)
  | "robustness" => some (handleSpecificationRobustness dops req)
  | "dockingPolytope" => some (handleSpecificationDockingPolytope dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
