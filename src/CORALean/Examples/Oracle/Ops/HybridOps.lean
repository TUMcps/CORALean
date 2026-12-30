import CORALean.HybridDynamics.Operations.LocationPotOut
import CORALean.ContDynamics.LinearSys.Operations.ReachFloatInput
import CORALean.ContSet.ZonoBundle.Float.Instances
import CORALean.Examples.Oracle.Ops.HybridGuardOps
import CORALean.Examples.Oracle.Ops.LinearSysOps
import CORALean.Examples.Oracle.Ops.NonlinearSysOps
import CORALean.Examples.Oracle.Ops.PolyZonotopeCodec
import CORALean.Examples.Oracle.Ops.PolyZonotopeHash
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.Examples.Oracle.Ops.SpecificationOps
import CORALean.HybridDynamics.Operations.CalcBasisBox
import CORALean.HybridDynamics.Operations.CheckSoundBranchesFloat
import CORALean.HybridDynamics.Operations.CalcBasisFlowFloat
import CORALean.HybridDynamics.Operations.CalcBasisPcaFloat
import CORALean.HybridDynamics.Operations.GuardGroups
import CORALean.HybridDynamics.Operations.CheckFlowFloat
import CORALean.HybridDynamics.Operations.ExprReachSoundFloat
import CORALean.HybridDynamics.Operations.GuardIntersectNondetFloat
import CORALean.HybridDynamics.Operations.GuardIntersectNondetHFloat
import CORALean.HybridDynamics.Operations.GuardIntersectPolytopeFloat
import CORALean.HybridDynamics.Operations.GuardIntersectPolytopeHFloat
import CORALean.HybridDynamics.Operations.GuardIntersectZonoGirardFloat
import CORALean.HybridDynamics.Operations.InputSetFloat
import CORALean.HybridDynamics.Operations.InstantJumps
import CORALean.HybridDynamics.Operations.JumpFloat
import CORALean.HybridDynamics.Operations.LocationGuardOrientFloat
import CORALean.HybridDynamics.Operations.LocationPotInt
import CORALean.HybridDynamics.Operations.PinCrossingFloat
import CORALean.HybridDynamics.Operations.LocationReachFloat
import CORALean.HybridDynamics.Operations.ReachQueueFloat
import CORALean.HybridDynamics.Operations.ReachSoundFloat
import CORALean.HybridDynamics.Operations.RegionReachFloat
import CORALean.Specification.Instances

/-!
# The hybrid-automaton ops: CORA's `location` and `transition` steps, and `hybridAutomaton.reach`

Thin adapters over the float definitions `references/coverage/hybridDynamics/location.md` links;
the wire shapes are in `experiments/oracle/README.md`. A location is the flow `A`, `B`, `c`, `E` of
`linearSys` with the input sets `U`, `W` (the origin when absent); invariant and transitions are not
needed by these steps. Indices are 0-based. A field an op does not list is refused by name.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       09-November-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The zero matrix. -/
private def aux_zeroMat (r c : Nat) : Mat 𝕋 r c := fun _ _ => FloatOps.zero

/-- A location of the flow `sys` with the input sets `U`, `W`, no invariant and the transitions
`trans`. -/
private def aux_location {n : Nat} (sys : LinearSys 𝕋 n) (U : Zonotope (Vec 𝕋 sys.m))
    (W : Zonotope (Vec 𝕋 sys.r)) (trans : List (Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k))
      Nat 𝕋 n)) : Location 𝒵[𝕋] (fun k => HPolytope 𝕋 (Vec 𝕋 k)) Nat 𝕋 n :=
  ⟨HPolytope.fullspace 𝕋 n, sys, U, W, trans⟩

/-- The location of the request's flow: `A`, `B`, `c`, `E`, and the input sets `U`, `W`. -/
private def aux_flowLocation (dops : DtypeOps 𝕋) (req : Json) :
    Except String (Σ n : Nat, Location 𝒵[𝕋] (fun k => HPolytope 𝕋 (Vec 𝕋 k)) Nat 𝕋 n) := do
  let d ← parseLinearSys dops req
  let U ← match fieldOpt req "U" with
    | some j => parseZonotopeFixed dops.readExact d.sys.m j
    | none => pure (Zonotope.origin (𝕋 := 𝕋) d.sys.m)
  let W ← match fieldOpt req "W" with
    | some j => parseZonotopeFixed dops.readExact d.sys.r j
    | none => pure (Zonotope.origin (𝕋 := 𝕋) d.sys.r)
  pure ⟨d.n, aux_location d.sys U W []⟩

/-- A zonotope list of the dimension `n` in field `name`. -/
private def aux_zonos (dops : DtypeOps 𝕋) (req : Json) (name : String) (n : Nat) :
    Except String (List (Zonotope (Vec 𝕋 n))) := do
  pure (← (← arrField req name).mapM (parseZonotopeFixed dops.readExact n)).toList

/-- The bases `Bs`, matrices `n × n`. -/
private def aux_bases (dops : DtypeOps 𝕋) (req : Json) (n : Nat) :
    Except String (List (Mat 𝕋 n n)) := do
  let js ← arrField req "Bs"
  let bs ← js.mapM fun j => do
    let ⟨r, M⟩ ← parseMatColsFixed dops.readExact n j
    if h : r = n then pure (h ▸ M : Mat 𝕋 n n)
    else throw s!"a basis has {r} rows, expected {n}"
  pure bs.toList

/-- The dimension of the zonotope `R0`. -/
private def aux_dim (req : Json) (name : String) : Except String Nat :=
  do natField (← field (← field req name) "c") "rows"

/-- `n`, `R0`, `R`, the bases of a guard-intersection request. -/
private def aux_guardInput (dops : DtypeOps 𝕋) (req : Json) :
    Except String (Σ n : Nat, List (Mat 𝕋 n n) × Zonotope (Vec 𝕋 n) ×
      List (Zonotope (Vec 𝕋 n))) := do
  let n ← aux_dim req "R0"
  pure ⟨n, ← aux_bases dops req n, ← parseZonotopeFixed dops.readExact n (← field req "R0"),
    ← aux_zonos dops req "R" n⟩

/-- `a` as an exact fraction. -/
private def aux_ratOf : ExactScalar → ℚ
  | .dy ⟨m, e⟩ => if e ≥ 0 then (m * 2 ^ e.toNat : ℤ) else (m : ℚ) / (2 ^ (-e).toNat : ℕ)
  | .decNeg m d => (m : ℚ) / (10 ^ d : ℕ)

/-- The zonotope reduced to `order`, `Reduce.reduce`. -/
private def aux_reduce {n : Nat} (order : Nat) (Z : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  Reduce.reduce Z order

/-- The time `q` as the exact scalar of the wire, `q` being dyadic. -/
private def aux_showTime (q : ℚ) : Except String Json :=
  if 2 ^ Nat.log2 q.den = q.den then
    pure (Json.str (showExactDyadic ⟨q.num, -(Nat.log2 q.den : Int)⟩))
  else throw "reach: a time is not dyadic"

/-- The transitions `guard`, `W`, `w`, `target` (reset `x ↦ W x + w`) of a location's object. -/
private def aux_transitions (dops : DtypeOps 𝕋) (n : Nat) (j : Json) :
    Except String (List (Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k)) Nat 𝕋 n)) := do
  let trs ← (← arrField j "transitions").mapM fun t => do
    let guard ← parseHPolytopeFixed dops.readExact n (← field t "guard")
    let ⟨r, W⟩ ← parseMatColsFixed dops.readExact n (← field t "W")
    let w ← parseVecFixed dops.readExact r (← field t "w")
    let target ← natField t "target"
    if hr : r = n then
      pure (⟨guard, hr ▸ W, hr ▸ w, target⟩ :
        Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k)) Nat 𝕋 n)
    else throw s!"a reset `W` has {r} rows, expected {n}"
  pure trs.toList

/-- A location of the automaton: the flow and input sets of the request's object, its invariant,
and its transitions. -/
private def aux_hybridLocation (dops : DtypeOps 𝕋) (n : Nat) (j : Json) :
    Except String (Location 𝒵[𝕋] (fun k => HPolytope 𝕋 (Vec 𝕋 k)) Nat 𝕋 n) := do
  let ⟨n', ℓ'⟩ ← aux_flowLocation dops j
  if h : n' = n then
    let ℓ : Location 𝒵[𝕋] (fun k => HPolytope 𝕋 (Vec 𝕋 k)) Nat 𝕋 n := h ▸ ℓ'
    let inv ← parseHPolytopeFixed dops.readExact n (← field j "invariant")
    pure { ℓ with inv := inv, trans := ← aux_transitions dops n j }
  else throw s!"a location has {n'} states, expected {n}"


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `location.potInt`: `Location.potInt`, the `(transition, set)` pairs whose guard may meet the
set, the transitions into `finalLoc` skipped. -/
def handleLocationPotInt (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "potInt" req ["guards", "targets", "finalLoc", "R"]
  -- the transitions: one guard each, into the location `targets` names
  let gs ← arrField req "guards"
  let Rj ← arrField req "R"
  let targets ← natArrField req "targets"
  if targets.size ≠ gs.size then throw "potInt: `targets` and `guards` differ in length"
  let n ← if h : 0 < Rj.size then natField (← field Rj[0] "c") "rows"
    else if h : 0 < gs.size then natField (← field gs[0] "A") "cols"
    else pure 0
  let trans ← (gs.zip targets).mapM fun (g, t) => do
    let guard ← parseHPolytopeFixed dops.readExact n g
    pure (⟨guard, aux_zeroMat n n, fun _ => FloatOps.zero, t⟩ :
      Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k)) Nat 𝕋 n)
  let Rs ← Rj.mapM (parseZonotopeFixed dops.readExact n)
  -- the flow is not read by `potInt`: a location with the zero flow carries the guards
  let finalLoc ← natField req "finalLoc"
  let sys : LinearSys 𝕋 n := ⟨0, 0, 0, 0, aux_zeroMat n n, aux_zeroMat n 0, fun _ => FloatOps.zero,
    aux_zeroMat 0 n, aux_zeroMat 0 0, fun _ => FloatOps.zero, aux_zeroMat n 0, aux_zeroMat 0 0⟩
  let ℓ := aux_location sys (Zonotope.origin 0) (Zonotope.origin 0) trans.toList
  let hits := Location.potInt ℓ Rs.toList finalLoc
  pure [("hits", Json.arr (hits.toArray.map fun (i, j) =>
    Json.arr #[Lean.toJson i, Lean.toJson j]))]

/-- `location.potOut`: `Location.potOut` of a box `invariant` and the boxes in the columns of `R`;
`ranges` holds the pairs `[first, last]` of 0-based positions to cut. -/
def handleLocationPotOut (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "potOut" req ["invariant", "R", "ranges"]
  let inv ← parseBox dops.readExact (← field req "invariant")
  let n := inv.n
  let M ← parseBoxMat dops.readExact (← field req "R")
  if h : M.r ≠ n then throw "potOut: `R` has one row per dimension" else
  let Rs : List (Interval (Vec 𝕋 n)) := (List.finRange M.c).map fun k =>
    ⟨fun i => M.I.inf (Fin.cast (not_not.1 h).symm i) k,
      fun i => M.I.sup (Fin.cast (not_not.1 h).symm i) k⟩
  let ranges ← (← arrField req "ranges").toList.mapM fun p => do
    match (p.getArr?.toOption.getD #[]).toList.map (·.getNat?.toOption) with
    | [some a, some b] => pure (a + 1, b + 1)
    | _ => throw "potOut: a range is `[first, last]`"
  -- the flow is not read by `potOut`: a location with the zero flow carries the invariant
  let sys : LinearSys 𝕋 n := ⟨0, 0, 0, 0, aux_zeroMat n n, aux_zeroMat n 0, fun _ => FloatOps.zero,
    aux_zeroMat 0 n, aux_zeroMat 0 0, fun _ => FloatOps.zero, aux_zeroMat n 0, aux_zeroMat 0 0⟩
  let ℓ : Location ℐ𝒱[𝕋] ℐ𝒱[𝕋] Nat 𝕋 n :=
    ⟨inv.I, sys, Interval.origin _, Interval.origin _, []⟩
  letI : ∀ k, IsDisjoint (ℐ𝒱[𝕋] k) (ℐ𝒱[𝕋] k) :=
    fun _ => isDisjointBoxOuter (S := ℐ𝒱[𝕋])
  let out := Location.potOut ℓ Rs (ranges.map (·.1)) (ranges.map (·.2))
  pure [("R", Json.arr (out.toArray.map fun I => printIntervalVec dops.showExact I))]

/-- `location.calcBasis`: `box`, and at the sets `R` `pca` and `flow` (the flow `A`, `c`), the
`hyperplane` a `normal` and for `flow` an offset `d`; `k` steps of the square root where the format
has no root of its own, default 8. -/
def handleLocationCalcBasis (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "calcBasis" req ["n", "enclose", "R", "hyperplane", "k", "A", "c"]
  let n ← natField req "n"
  let names ← match ← field req "enclose" with
    | .arr a => a.mapM fun j => match j.getStr? with
      | .ok s => pure s
      | .error _ => throw "calcBasis: `enclose` must hold strings"
    | .str s => pure #[s]
    | _ => throw "calcBasis: `enclose` must be a string or a list of strings"
  let k ← if (fieldOpt req "k").isSome then natField req "k" else pure 8
  -- one basis per name
  let Bs ← names.mapM fun s =>
    if s = "box" then pure (printMat dops.showExact (Location.calcBasisBox 𝕋 n))
    else if s = "pca" then do
      let Rs ← aux_zonos dops req "R" n
      let hyp ← match fieldOpt req "hyperplane" with
        | some hp => pure (some (← parseVecFixed dops.readExact n (← field hp "normal")))
        | none => pure none
      pure (printMat dops.showExact (Location.calcBasisPcaFloat k Rs hyp))
    else if s = "flow" then do
      -- the linear flow, and the guard if it is a hyperplane
      let Rs ← aux_zonos dops req "R" n
      if Rs.isEmpty then throw "calcBasis: `flow` needs a set in `R`"
      let ⟨r, A⟩ ← parseMatColsFixed dops.readExact n (← field req "A")
      let A : Mat 𝕋 n n ← if h : r = n then pure (h ▸ A)
        else throw s!"calcBasis: `A` has {r} rows, expected {n}"
      let c ← if (fieldOpt req "c").isNone then pure fun _ => FloatOps.zero
        else parseVecFixed dops.readExact n (← field req "c")
      let hyp ← match fieldOpt req "hyperplane" with
        | some hp => pure (some (← parseVecFixed dops.readExact n (← field hp "normal"),
            ← dops.readExact "d" (← scalarField hp "d")))
        | none => pure none
      match Location.calcBasisFlowFloat k A c Rs hyp with
      | some B => pure (printMat dops.showExact B)
      | none => throw "calcBasis: the flow vanishes at the mean of the centers"
    else throw s!"calcBasis: `{s}` has no float definition, only `box`, `pca` and `flow`"
  pure [("B", Json.arr Bs)]

/-- `location.checkFlow`: `Location.checkFlowFloat`, per set. -/
def handleLocationCheckFlow (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "checkFlow" req ["A", "B", "c", "E", "U", "W", "hyperplane", "R"]
  let ⟨n, ℓ⟩ ← aux_flowLocation dops req
  let hp ← field req "hyperplane"
  let nrm ← parseVecFixed dops.readExact n (← field hp "normal")
  let d ← dops.readExact "d" (← scalarField hp "d")
  let Rs ← aux_zonos dops req "R" n
  let keep := Rs.zipIdx.filterMap fun (R, i) =>
    if (ℓ.checkFlowFloat nrm d [R]).isEmpty then none else some i
  pure [("keep", Json.arr (keep.toArray.map Lean.toJson))]

/-- `location.guardOrient`: `Location.guardOrientFloat?`, the normal of a guard hyperplane out of
the invariant; `normal` and `d` are `null` where neither side is certified. -/
def handleLocationGuardOrient (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "guardOrient" req ["invariant", "hyperplane"]
  let n ← natField (← field (← field req "invariant") "A") "cols"
  let inv ← parseHPolytopeFixed dops.readExact n (← field req "invariant")
  let hp ← field req "hyperplane"
  let nrm ← parseVecFixed dops.readExact n (← field hp "normal")
  let d ← dops.readExact "d" (← scalarField hp "d")
  -- the orientation reads the invariant only: a location with the zero flow carries it
  let sys : LinearSys 𝕋 n := ⟨0, 0, 0, 0, aux_zeroMat n n, aux_zeroMat n 0, fun _ => FloatOps.zero,
    aux_zeroMat 0 n, aux_zeroMat 0 0, fun _ => FloatOps.zero, aux_zeroMat n 0, aux_zeroMat 0 0⟩
  let ℓ := { aux_location sys (Zonotope.origin 0) (Zonotope.origin 0) [] with inv := inv }
  match ℓ.guardOrientFloat? nrm d with
  | some (nv, γ) => pure [("normal", printVec dops.showExact nv),
      ("d", Json.str (dops.showExact γ))]
  | none => pure [("normal", Json.null), ("d", Json.null)]

/-- `location.guardIntersect_zonoGirard`: `Location.guardIntersectZonoGirardFloat`. -/
def handleGuardZonoGirard (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "guardIntersect_zonoGirard" req ["Bs", "R0", "R", "normal", "gamma"]
  let ⟨n, Bs, R0, Rs⟩ ← aux_guardInput dops req
  let nv ← parseVecFixed dops.readExact n (← field req "normal")
  let γ ← dops.readExact "gamma" (← scalarField req "gamma")
  let zB := Location.guardIntersectZonoGirardFloat Bs R0 Rs nv γ
  pure [("zB", printZonoBundle dops.showExact zB)]

/-- The guard of a request: a constrained zonotope when it has generators `G`, else a halfspace
polytope `A`, `b`, `Ae`, `be`. -/
private def aux_guard (dops : DtypeOps 𝕋) (req : Json) (n : Nat) :
    Except String (ConZonotope 𝕋 (Vec 𝕋 n) ⊕ HPolytope 𝕋 (Vec 𝕋 n)) := do
  let g ← field req "guard"
  if (fieldOpt g "G").isSome then pure (.inl (← parseConZonotopeFixed dops.readExact n g))
  else pure (.inr (← parseHPolytopeFixed dops.readExact n g))

/-- The box of a cut, asked for with a polytope guard: `box` is `"fm"` (default, `fmPasses`
Fourier-Motzkin passes), `"cert"` (the simplex's dual certificates, no `fmPasses`) or `"both"` (the
intersection of the two, `fmPasses`). -/
private def aux_boxMethod (req : Json) : Except String ConZonotope.BoxMethod := do
  let passes := fieldOpt req "fmPasses"
  let box ← match fieldOpt req "box" with
    | none => pure "fm"
    | some _ => strField req "box"
  let k ← match passes with
    | some _ => natField req "fmPasses"
    | none => pure 0
  match box, passes with
  | "fm", some _ => pure (.fm k)
  | "both", some _ => pure (.both k)
  | "cert", none => pure .cert
  | "fm", none | "both", none =>
    throw "a polytope guard needs `fmPasses`, the Fourier-Motzkin passes of the box of a cut"
  | "cert", some _ => throw "`box` \"cert\" takes no `fmPasses`"
  | b, _ => throw s!"`box` is \"fm\", \"cert\" or \"both\", not \"{b}\""

/-- `location.guardIntersect_nondetGuard`: `Location.guardIntersectNondetFloat` for a constrained
zonotope guard, `Location.guardIntersectNondetHFloat` for a polytope guard (`fmPasses`). -/
def handleGuardNondet (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "guardIntersect_nondetGuard" req ["Bs", "R0", "R", "guard", "fmPasses", "box"]
  let ⟨n, Bs, R0, Rs⟩ ← aux_guardInput dops req
  match ← aux_guard dops req n with
  | .inl guard =>
    if (fieldOpt req "fmPasses").isSome ∨ (fieldOpt req "box").isSome then
      throw "`fmPasses` and `box` are for a polytope guard"
    pure [("zB", printZonoBundle dops.showExact
      (Location.guardIntersectNondetFloat Bs R0 Rs guard))]
  | .inr guard =>
    pure [("zB", printZonoBundle dops.showExact
      (Location.guardIntersectNondetHFloat (← aux_boxMethod req) Bs R0 Rs guard))]

/-- `location.guardIntersect_conZonotope`: `Location.guardIntersectPolytopeFloat` on the sets
reduced to `guardOrder`, for a constrained zonotope guard, `Location.guardIntersectPolytopeHFloat`
for a polytope guard (`fmPasses`). -/
def handleGuardConZonotope (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "guardIntersect_conZonotope" req
    ["Bs", "R0", "R", "guard", "guardOrder", "fmPasses", "box"]
  let ⟨n, Bs, R0, Rs⟩ ← aux_guardInput dops req
  let order ← natField req "guardOrder"
  match ← aux_guard dops req n with
  | .inl guard =>
    if (fieldOpt req "fmPasses").isSome ∨ (fieldOpt req "box").isSome then
      throw "`fmPasses` and `box` are for a polytope guard"
    pure [("zB", printZonoBundle dops.showExact (Location.guardIntersectPolytopeFloat Bs
      (aux_reduce order R0) (Rs.map (aux_reduce order)) guard))]
  | .inr guard =>
    pure [("zB", printZonoBundle dops.showExact (Location.guardIntersectPolytopeHFloat
      (← aux_boxMethod req) Bs (aux_reduce order R0) (Rs.map (aux_reduce order)) guard))]

/-- `location.guardGroups`: `Location.guardGroups`, the hits grouped by guard and split at gaps. -/
def handleLocationGuardGroups (_dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "guardGroups" req ["hits"]
  let hits ← (← arrField req "hits").mapM fun h => do
    let a ← match h with
      | .arr a => pure a
      | _ => throw "guardGroups: every hit is `[transition, set]`"
    if a.size ≠ 2 then throw "guardGroups: every hit is `[transition, set]`"
    match a[0]!.getNat?, a[1]!.getNat? with
    | .ok t, .ok i => pure (t, i)
    | _, _ => throw "guardGroups: a hit holds natural numbers"
  let groups := Location.guardGroups hits.toList
  pure [("groups", Json.arr (groups.toArray.map fun (g, r) => Json.mkObj
    [("transition", Lean.toJson g), ("sets", Json.arr (r.toArray.map Lean.toJson)),
     ("minInd", Lean.toJson (r.headD 0)), ("maxInd", Lean.toJson (r.getLastD 0))]))]

/-- The windows of a crossing: the members of all sets and of all time-point sets in one list
each, `counts` of them per window, and `times` with the start and the end of each. -/
private def aux_windows {n : Nat} : List Nat → List (Zonotope (Vec 𝕋 n)) →
    List (Zonotope (Vec 𝕋 n)) → List (𝕋 × 𝕋) →
    List (FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋)
  | k :: ks, sets, stops, (a, b) :: ts =>
    ⟨ZonoBundle.ofList (sets.take k), ZonoBundle.ofList (stops.take k), a, a, b, b⟩ ::
      aux_windows ks (sets.drop k) (stops.drop k) ts
  | _, _, _, _ => []

/-- `location.pinCrossing`: `Location.pinCrossingFloat`, a hyperplane crossing of the flow
`x' = A x + v`, `v ∈ V`, pinned to a time point: the set there and the times of the crossing;
`zB` is null if it is not pinned. -/
def handleLocationPinCrossing (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "pinCrossing" req ["A", "V", "normal", "gamma", "dt", "P0", "counts", "sets",
    "stops", "starts", "ends"]
  let n ← aux_dim req "V"
  let ⟨r, A⟩ ← parseMatColsFixed dops.readExact n (← field req "A")
  let V ← parseZonotopeFixed dops.readExact n (← field req "V")
  let nv ← parseVecFixed dops.readExact n (← field req "normal")
  let γ ← dops.readExact "gamma" (← scalarField req "gamma")
  let Δt ← dops.readExact "dt" (← scalarField req "dt")
  let P₀ ← aux_zonos dops req "P0" n
  let counts := (← natArrField req "counts").toList
  -- the windows, their members split off the two flat lists by `counts`
  let starts ← parseVecFixed dops.readExact counts.length (← field req "starts")
  let ends ← parseVecFixed dops.readExact counts.length (← field req "ends")
  let ws := aux_windows counts (← aux_zonos dops req "sets" n) (← aux_zonos dops req "stops" n)
    (List.ofFn fun i => (starts i, ends i))
  if hr : r ≠ n then throw "pinCrossing: `A` is square" else
  match ws with
  | [] => throw "pinCrossing: at least one window"
  | w :: rest =>
    match Location.pinCrossingFloat ((not_not.1 hr) ▸ A) V nv γ Δt (ZonoBundle.ofList P₀) w
        rest with
    | some (zB, a, b) => pure [("zB", printZonoBundle dops.showExact zB),
        ("start", Json.str (dops.showExact a)), ("end", Json.str (dops.showExact b))]
    | none => pure [("zB", Json.null)]

/-- `location.reach`: `Location.reachFloat`, one stay from `X0`, the horizon `tFinal` in steps of
`timeStep`. -/
def handleLocationReach (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reach" req ["A", "B", "c", "E", "U", "W", "X0", "tFinal", "timeStep",
    "taylorTerms", "zonotopeOrder"]
  let ⟨n, ℓ⟩ ← aux_flowLocation dops req
  let X0 ← parseZonotopeFixed dops.readExact n (← field req "X0")
  let tFinal ← scalarField req "tFinal"
  let Δt ← dops.readExact "timeStep" (← scalarField req "timeStep")
  let options : LinearSys.ReachFloatOptions 𝕋 :=
    { Δt := Δt, η := ← natField req "taylorTerms", ρ := ← natField req "zonotopeOrder" }
  match ℓ.reachFloat (aux_ratOf tFinal) options X0 with
  | none => throw "reach: no admissible Taylor order was found, or tFinal/timeStep is not a \
      positive integer"
  | some Rti => pure [("timeInterval", Json.arr (Rti.toArray.map (printZonotope dops.showExact)))]

/-- `transition.jump`: `Transition.jumpFloat`, `W Rg + w`. -/
def handleTransitionJump (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "jump" req ["W", "w", "Rg"]
  let dR ← parseZonotope dops.readExact (← field req "Rg")
  let ⟨r, W⟩ ← parseMatColsFixed dops.readExact dR.n (← field req "W")
  let w ← parseVecFixed dops.readExact r (← field req "w")
  if h : r = dR.n then
    let e : Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k)) Nat 𝕋 dR.n :=
      ⟨HPolytope.fullspace 𝕋 dR.n, h ▸ W, h ▸ w, 0⟩
    pure [("Z", printZonotope dops.showExact (e.jumpFloat dR.Z))]
  else throw s!"jump: `W` has {r} rows, expected {dR.n}; a reset to another dimension is not \
    modelled"

/-- `hybridAutomaton.reach`: `HybridAutomaton.reachQueueFloat`, CORA's `hybridAutomaton/reach` loop
with `zonoGirard` in the `'box'` or `'pca'` basis and `checkFlow` (default true); `branches`, per
stay the location, the producing branch, the sets and the two ends of the start time. -/
def handleHybridAutomatonReach (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reach" req ["locations", "startLoc", "R0", "tStart", "tFinal", "taylorTerms",
    "zonotopeOrder", "finalLoc", "guardIntersect", "enclose", "checkFlow", "fuel", "k"]
  -- the one guard intersection and basis that have a float definition
  if (← strField req "guardIntersect") ≠ "zonoGirard" then
    throw "reach: `guardIntersect` is served as \"zonoGirard\" only"
  let enclose := (← arrField req "enclose").toList.map fun e => e.getStr?.toOption
  if enclose ≠ [some "box"] ∧ enclose ≠ [some "pca"] then
    throw "reach: `enclose` is served as [\"box\"] or [\"pca\"] only (a bundle of several bases \
      starts a stay from a zonoBundle, `flow`: no float definition)"
  let k ← if (fieldOpt req "k").isSome then natField req "k" else pure 8
  let locs ← arrField req "locations"
  let n ← match locs[0]? with
    | some j => natField (← field j "A") "cols"
    | none => throw "reach: no location"
  -- every location with its own time step
  let ls ← locs.mapM fun j => do
    pure (← aux_hybridLocation dops n j, ← dops.readExact "timeStep" (← scalarField j "timeStep"))
  match ls.toList with
  | [] => throw "reach: no location"
  | (ℓ₀, Δ₀) :: _ =>
    -- the automaton, the options of the loop and the start
    let HA : HybridAutomaton 𝒵[𝕋] (fun k => HPolytope 𝕋 (Vec 𝕋 k)) Nat 𝕋 n :=
      ⟨fun i => (ls[i]?.map (·.1)).getD ℓ₀⟩
    let finalLoc ← if (fieldOpt req "finalLoc").isSome then natField req "finalLoc"
      else pure ls.size
    let fuel ← if (fieldOpt req "fuel").isSome then natField req "fuel" else pure 1000
    -- CORA's `checkFlow` filter of the crossings, on unless asked off
    let checkFlow ← match fieldOpt req "checkFlow" with
      | none => pure true
      | some j => match j.getBool? with
        | .ok b => pure b
        | .error _ => throw "reach: `checkFlow` must be true or false"
    let options : HybridReachOptions Nat 𝕋 :=
      { Δt := fun i => (ls[i]?.map (·.2)).getD Δ₀, η := ← natField req "taylorTerms",
        ρ := ← natField req "zonotopeOrder", tFinal := aux_ratOf (← scalarField req "tFinal"),
        finalLoc := finalLoc, checkFlow := checkFlow, fuel := fuel }
    let X₀ ← parseZonotopeFixed dops.readExact n (← field req "R0")
    let tStart := aux_ratOf (← scalarField req "tStart")
    -- the queue of CORA's loop, from the start set
    let basis : BasisRule 𝕋 n := fun nv _ Rs =>
      if enclose = [some "pca"] then Location.calcBasisPcaFloat k Rs (some nv)
      else Location.calcBasisBox 𝕋 n
    match HA.reachQueueFloat basis options tStart (← natField req "startLoc") X₀ with
    | none => throw "reach: a pass failed (a guard that is not a bare hyperplane, no admissible \
        Taylor order, a step that is not positive) or the queue did not empty in `fuel` passes"
    | some bs =>
      -- one object per branch
      let out ← bs.mapM fun b => do
        pure (Json.mkObj [("loc", Lean.toJson b.loc),
          ("parent", match b.parent with | some i => Lean.toJson i | none => Json.null),
          ("timeInterval", Json.arr (b.sets.toArray.map (printZonotope dops.showExact))),
          ("tStart", Json.arr #[← aux_showTime b.tlo, ← aux_showTime b.thi])])
      pure [("branches", Json.arr out.toArray)]

/-- A natural number of the request, or `d` when absent. -/
private def aux_natOr (req : Json) (name : String) (d : Nat) : Except String Nat :=
  match fieldOpt req name with
  | some _ => natField req name
  | none => pure d

/-- The guard intersection of a `reachSound` request: `guardIntersect`, with `box` and `fmPasses`
where a cut is boxed and `guardOrder` where the sets are reduced first. -/
private def aux_guardMethod (req : Json) : Except String GuardMethod := do
  match ← strField req "guardIntersect" with
  | "zonoGirard" => pure .zonoGirard
  | "nondetGuard" => pure (.nondet (← aux_boxMethod req))
  | "conZonotope" => pure (.conZonotope (← natField req "guardOrder") (← aux_boxMethod req))
  | s => throw s!"reachSound: `guardIntersect` is \"zonoGirard\", \"nondetGuard\" or \
      \"conZonotope\", not \"{s}\""

/-- The bases of a crossing in the order of `enclose`: `eye(n)` and the principal axes of the
generators of all members, projected on a hyperplane guard; stored, since a basis is read often. -/
private def aux_enclose (names : List String) (k n : Nat) (nv : Option (Vec 𝕋 n))
    (Rs : List (ZonoBundle (Vec 𝕋 n))) : List (Mat 𝕋 n n) :=
  let stored : List (Interval (Mat 𝕋 n n)) := names.map fun s =>
    let B := if s = "pca" then
        Location.calcBasisPcaFloat k (Rs.flatMap fun R => List.ofFn R.Z) nv
      else Location.calcBasisBox 𝕋 n
    (Interval.point B).materialiseMat
  stored.map Interval.sup

/-- The bases a `reachSound` request names in `enclose`, with `k` sweeps (default 8). -/
private def aux_encloseBases (n : Nat) (req : Json) :
    Except String (Option (Vec 𝕋 n) → List (ZonoBundle (Vec 𝕋 n)) → List (Mat 𝕋 n n)) := do
  let names ← (← arrField req "enclose").toList.mapM fun e => match e.getStr? with
    | .ok "box" => pure "box"
    | .ok "pca" => pure "pca"
    | _ => throw "reachSound: `enclose` lists \"box\" and \"pca\""
  if names.isEmpty then throw "reachSound: `enclose` is empty"
  let k ← aux_natOr req "k" 8
  pure (aux_enclose names k n)

-- the reply's `members` are what the steps of the guard cut compute
set_option linter.stepOf false

/-- `location.guardCut` for a polytope guard: the parts of `Location.guardCutFloat` on the bundles
`R`, per basis of `enclose` the basis `B`, the constrained zonotopes `cuts` that are boxed, the
box `lo`, `hi` and the member `Z`; `empty` where that basis certainly has none, as then the cut. -/
private def aux_guardCutPolytope (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "guardCut" req
    ["n", "guard", "R", "guardIntersect", "guardOrder", "fmPasses", "box", "enclose", "k"]
  let n ← natField req "n"
  let guard ← parseHPolytopeFixed dops.readExact n (← field req "guard")
  let method ← aux_guardMethod req
  let Rs ← (← arrField req "R").toList.mapM (parseZonoBundleFixed dops.readExact n)
  match Rs with
  | [] => throw "guardCut: `R` needs a set"
  | R₀ :: rest =>
    if Rs.any (fun R => R.k == 0) || Location.step_cutRefused method guard then
      throw "guardCut: a bundle without a member, or `zonoGirard` on a guard without an equality"
    -- the hyperplane, the box of all sets and the bases, as `guardCutFloat` takes them
    let (nv, γ) := guard.firstEquality?.getD (fun _ => FloatOps.zero, FloatOps.zero)
    let X := Location.step_cutHull R₀ rest
    let Bs := (← aux_encloseBases n req) (guard.firstEquality?.map Prod.fst) Rs
    let members := Bs.map fun B =>
      let cuts := (Location.step_cutSets method guard X Rs B).map
        (printConZonotope dops.showExact)
      let basis := [("B", printMat dops.showExact B), ("cuts", Json.arr cuts.toArray)]
      match Location.step_cutBasisBox method guard nv γ X Rs B,
          Location.step_cutBasis method guard nv γ X Rs B with
      | some box, some Z => Json.mkObj (basis ++ [("lo", printVec dops.showExact box.inf),
          ("hi", printVec dops.showExact box.sup), ("Z", printZonotope dops.showExact Z)])
      | _, _ => Json.mkObj (basis ++ [("empty", Json.bool true)])
    pure [("members", Json.arr members.toArray)]

set_option linter.stepOf true

/-- Every op of this file, without the `location.` and `transition.` prefixes. -/
def locationOpNames : List String :=
  [ "potInt", "potOut", "calcBasis", "checkFlow", "guardIntersect_zonoGirard",
    "guardIntersect_nondetGuard",
    "guardIntersect_conZonotope", "guardGroups", "reach", "guardOrient", "guardInward",
    "guardCut", "guardMiss", "pinCrossing",
    "guardIntersect_levelSet" ]

/-- `op` of `location.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleLocationOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "potInt" => some (handleLocationPotInt dops req)
  | "potOut" => some (handleLocationPotOut dops req)
  | "calcBasis" => some (handleLocationCalcBasis dops req)
  | "checkFlow" => some (handleLocationCheckFlow dops req)
  | "guardIntersect_zonoGirard" => some (handleGuardZonoGirard dops req)
  | "guardIntersect_nondetGuard" => some (handleGuardNondet dops req)
  | "guardIntersect_conZonotope" => some (handleGuardConZonotope dops req)
  | "guardGroups" => some (handleLocationGuardGroups dops req)
  | "reach" => some (handleLocationReach dops req)
  | "pinCrossing" => some (handleLocationPinCrossing dops req)
  | "guardOrient" => some (handleLocationGuardOrient dops req)
  | "guardInward" => some (handleLocationGuardInward dops req)
  | "guardCut" => some (
      -- a polytope guard has no `constraints`
      if ((field req "guard").toOption.bind (fieldOpt · "constraints")).isSome then
        handleLocationGuardCut dops req
      else aux_guardCutPolytope dops req)
  | "guardMiss" => some (handleLocationGuardMiss dops req)
  | "guardIntersect_levelSet" => some (handleGuardIntersectLevelSet dops req)
  | _ => none

/-- Every op of `transition.`. -/
def transitionOpNames : List String := [ "build", "jump" ]

/-- `op` of `transition.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleTransitionOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  -- the constructed transition (guard, linear reset, target) and a jump through its reset
  | "build" => some (do
      checkFields op req ["guard", "W", "w", "target", "Rg"]
      let dR ← parseZonotope dops.readExact (← field req "Rg")
      let guard ← parseHPolytopeFixed dops.readExact dR.n (← field req "guard")
      let ⟨r, W⟩ ← parseMatColsFixed dops.readExact dR.n (← field req "W")
      let w ← parseVecFixed dops.readExact r (← field req "w")
      let target ← natField req "target"
      if h : r = dR.n then
        let e : Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k)) Nat 𝕋 dR.n :=
          ⟨guard, h ▸ W, h ▸ w, target⟩
        pure [("guard", printHPolytope dops.showExact e.guard), ("W", printMat dops.showExact e.W),
          ("w", printVec dops.showExact e.w), ("target", Lean.toJson e.target),
          ("Z", printZonotope dops.showExact (e.jumpFloat dR.Z))]
      else throw s!"build: `W` has {r} rows, expected {dR.n}")
  | "jump" => some (handleTransitionJump dops req)
  | _ => none

/-- The branches of a sound reach: the location, the producing branch, the sets of the windows and
the two ends of the times of every set. -/
private def aux_showBranches (dops : DtypeOps 𝕋) {n : Nat}
    (bs : List (HybridSoundBranch Nat (ZonoBundle (Vec 𝕋 n)) 𝕋)) : Resp :=
  let time := fun t => Json.str (dops.showExact t)
  let out := bs.map fun b => Json.mkObj [("loc", Lean.toJson b.loc),
    ("parent", match b.parent with | some i => Lean.toJson i | none => Json.null),
    ("sets", Json.arr (b.windows.toArray.map fun w => printZonoBundle dops.showExact w.set)),
    ("times", Json.arr (b.windows.toArray.map fun w => Json.arr #[time w.tlo, time w.thi]))]
  pure [("branches", Json.arr out.toArray)]

/-- `specs` of a reach request, absent as none: per specification `set`, a halfspace polytope,
`kind`, optionally `window` `{"lo", "hi"}` and `locations` (none: every location). -/
private def aux_reachSpecs (dops : DtypeOps 𝕋) (n : Nat) (req : Json) :
    Except String (Option (List (List Nat × NeurNetContrSys.VerifySpec 𝕋 n))) := do
  if (fieldOpt req "specs").isNone then pure none else
    let specs ← (← arrField req "specs").toList.mapM fun j => do
      checkFields "specs" j ["set", "kind", "window", "locations"]
      let kind ← specKindField j
      let P ← parseHPolytopeFixed dops.readExact n (← field j "set")
      let window ← match fieldOpt j "window" with
        | none => pure none
        | some w => do
          checkFields "window" w ["lo", "hi"]
          pure (some (aux_ratOf (← scalarField w "lo"), aux_ratOf (← scalarField w "hi")))
      let locations ← match fieldOpt j "locations" with
        | none => pure []
        | some _ => (← arrField j "locations").toList.mapM fun v => v.getNat?
      pure (locations, (⟨window, ⟨P, kind⟩⟩ : NeurNetContrSys.VerifySpec 𝕋 n))
    pure (some specs)

/-- `hybridAutomaton.reachSound`: `HybridAutomaton.reachSoundFloat`, the reach over zonotope bundles
that holds every run up to `tFinal`; a location may carry a certificate `P`, `L`, `a`, `growth`,
which is checked. `branches`: per stay `loc`, `parent`, the `sets` and their `times`. -/
def handleHybridAutomatonReachSound (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reachSound" req ["locations", "startLoc", "R0", "tStart", "tFinal", "zonotopeOrder",
    "finalLoc", "guardIntersect", "enclose", "guardOrder", "box", "fmPasses", "checkFlow", "fuel",
    "k", "curvature", "specs"]
  let checkFlow ← match fieldOpt req "checkFlow" with
    | none => pure true
    | some j => match j.getBool? with
      | .ok b => pure b
      | .error _ => throw "reachSound: `checkFlow` must be true or false"
  -- every location with its own time step and Lyapunov certificate
  let locs ← arrField req "locations"
  let n ← match locs[0]? with
    | some j => natField (← field j "A") "cols"
    | none => throw "reachSound: no location"
  let ls ← locs.mapM fun j => do
    pure (← aux_hybridLocation dops n j, ← dops.readExact "timeStep" (← scalarField j "timeStep"),
      ← parseLyapunovCert dops n j)
  match ls.toList with
  | [] => throw "reachSound: no location"
  | (ℓ₀, Δ₀, _) :: _ =>
    let HA : HybridAutomaton 𝒵[𝕋] (fun k => HPolytope 𝕋 (Vec 𝕋 k)) Nat 𝕋 n :=
      ⟨fun i => (ls[i]?.map (·.1)).getD ℓ₀⟩
    -- the options
    let finalLoc ← aux_natOr req "finalLoc" ls.size
    let basis ← aux_encloseBases n req
    let options : HybridSoundOptions Nat 𝕋 n :=
      { Δt := fun i => (ls[i]?.map (·.2.1)).getD Δ₀, cert := fun i => ls[i]?.bind (·.2.2),
        speed := ← parseCurvatureSpeed req,
        ρ := ← natField req "zonotopeOrder",
        tFinal := ← dops.readExact "tFinal" (← scalarField req "tFinal"),
        final := fun i => i == finalLoc, method := ← aux_guardMethod req,
        basis := fun _ => basis, checkFlow := checkFlow, fuel := ← aux_natOr req "fuel" 1000 }
    let X₀ ← parseZonoBundleFixed dops.readExact n (← field req "R0")
    let tStart ← dops.readExact "tStart" (← scalarField req "tStart")
    let specs ← aux_reachSpecs dops n req
    match HA.reachSoundFloat options tStart (← natField req "startLoc") X₀ with
    -- with specifications a reach that gives no branches is a verdict: not verified
    | none => match specs with
      | some _ => pure [("verified", false)]
      | none => throw "reachSound: a stay has no enclosure (step size, scaling), `zonoGirard` met \
        a guard without an equality row, a set has no zonotope, or the queue did not empty in \
        `fuel` passes"
    | some bs => do
      let shown ← aux_showBranches dops bs
      match specs with
      | none => pure shown
      | some specs =>
        let verified := HybridSoundBranch.checkFloat specs (ToRat.toRat tStart)
          (ToRat.toRat options.tFinal) bs
        pure (shown ++ [("verified", Json.bool verified)])

/-- A location with a nonlinear flow: `m`, the trees `f`, the input set `U` (the origin when
absent), the invariant and the transitions. -/
private def aux_exprLocation (dops : DtypeOps 𝕋) (n : Nat) (j : Json) :
    Except String (ExprLocation Nat 𝕋 n) := do
  let m ← aux_natOr j "m" 0
  let fs ← (← arrField j "f").mapM (parseDynExpr dops n m)
  if h : fs.size = n then
    let U ← match fieldOpt j "U" with
      | some u => parseZonotopeFixed dops.readExact m u
      | none => pure (Zonotope.origin m)
    let inv ← parseHPolytopeFixed dops.readExact n (← field j "invariant")
    let trans ← aux_transitions dops n j
    pure ⟨m, fun i => fs[i.val]'(h ▸ i.isLt), U, inv, trans⟩
  else throw s!"`f` has {fs.size} components, expected n = {n}"

/-- `hybridAutomaton.reachSoundNonlinear`: `ExprAutomaton.reachSoundFloat`, the reach with nonlinear
flows, by linearization with the error loop, that holds every run up to `tFinal`; `branches` as
`reachSound`. -/
def handleHybridAutomatonReachSoundNonlinear (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reachSoundNonlinear" req ["n", "locations", "startLoc", "R0", "tStart", "tFinal",
    "taylorTerms", "zonotopeOrder", "p", "enlarge", "rounds", "finalLoc", "guardIntersect",
    "enclose", "guardOrder", "box", "fmPasses", "fuel", "k", "specs"]
  let n ← natField req "n"
  -- every location with its own time step
  let ls ← (← arrField req "locations").mapM fun j => do
    pure (← aux_exprLocation dops n j, ← dops.readExact "timeStep" (← scalarField j "timeStep"))
  match ls.toList with
  | [] => throw "reachSoundNonlinear: no location"
  | (ℓ₀, Δ₀) :: _ =>
    let HA : ExprAutomaton Nat 𝕋 n := ⟨fun i => (ls[i]?.map (·.1)).getD ℓ₀⟩
    -- the options, `enlarge` CORA's double 1.1 when absent
    let finalLoc ← aux_natOr req "finalLoc" ls.size
    let basis ← aux_encloseBases n req
    let enlarge ← match fieldOpt req "enlarge" with
      | some _ => do dops.readExact "enlarge" (← scalarField req "enlarge")
      | none => dops.readExact "enlarge" (.dy ⟨2476979795053773, -51⟩)
    let options : ExprSoundOptions Nat 𝕋 n :=
      { Δt := fun i => (ls[i]?.map (·.2)).getD Δ₀, η := ← natField req "taylorTerms",
        ρ := ← natField req "zonotopeOrder", enlarge := enlarge,
        rounds := ← aux_natOr req "rounds" 10000, p := ← natField req "p",
        tFinal := ← dops.readExact "tFinal" (← scalarField req "tFinal"),
        final := fun i => i == finalLoc, method := ← aux_guardMethod req,
        basis := fun _ => basis, fuel := ← aux_natOr req "fuel" 1000 }
    let X₀ ← parseZonoBundleFixed dops.readExact n (← field req "R0")
    let tStart ← dops.readExact "tStart" (← scalarField req "tStart")
    let specs ← aux_reachSpecs dops n req
    match HA.reachSoundFloat options tStart (← natField req "startLoc") X₀ with
    -- with specifications a reach that gives no branches is a verdict: not verified
    | none => match specs with
      | some _ => pure [("verified", false)]
      | none => throw "reachSoundNonlinear: a linearized step failed (its error loop, or a box \
        left the domain of the flow), `zonoGirard` met a guard without an equality row, a set has \
        no zonotope, or the queue did not empty in `fuel` passes"
    | some bs => do
      let shown ← aux_showBranches dops bs
      match specs with
      | none => pure shown
      | some specs =>
        let verified := HybridSoundBranch.checkFloat specs (ToRat.toRat tStart)
          (ToRat.toRat options.tFinal) bs
        pure (shown ++ [("verified", Json.bool verified)])

/-- A location of `reachSoundPoly`: `m`, the trees `f`, the input set `U` (the origin when absent),
the invariant and the transitions `guard`, `W`, `w`, `target`. -/
private def aux_regionLocation (dops : DtypeOps 𝕋) (n : Nat) (j : Json) :
    Except String (RegionLocation Nat 𝕋 n) := do
  let m ← aux_natOr j "m" 0
  let fs ← (← arrField j "f").mapM (parseDynExpr dops n m)
  if h : fs.size = n then
    let U ← match fieldOpt j "U" with
      | some u => parseZonotopeFixed dops.readExact m u
      | none => pure (Zonotope.origin m)
    let trans ← (← arrField j "transitions").toList.mapM fun t => do
      let ⟨r, W⟩ ← parseMatColsFixed dops.readExact n (← field t "W")
      if hr : r = n then
        let guard ← parseGuardRegion dops "reachSoundPoly" n (← field t "guard")
        pure ({ guard, W := hr ▸ W,
                w := ← parseVecFixed dops.readExact n (← field t "w"),
                target := ← natField t "target" } : Transition (GuardRegion 𝕋) Nat 𝕋 n)
      else throw s!"`W` has {r} rows, expected {n}"
    let inv ← parseGuardRegion dops "reachSoundPoly" n (← field j "invariant")
    pure ⟨m, fun i => fs[i.val]'(h ▸ i.isLt), U, inv, trans⟩
  else throw s!"`f` has {fs.size} components, expected n = {n}"

/-- How a flow is stepped: `alg` `"lin"` (with `tensorOrder` and its orders) or `"poly"` (with
`redFactor` and `rootSteps`). -/
private def aux_polyStepMethod (dops : DtypeOps 𝕋) (req : Json) :
    Except String (NonlinearSys.PolyStepMethod 𝕋) := do
  match ← strField req "alg" with
  | "lin" => pure (.lin (← parseTensor3 req))
  | "poly" => pure (.poly (← dops.readExact "redFactor" (← scalarField req "redFactor"))
      (← aux_natOr req "rootSteps" 8))
  | s => throw s!"reachSoundPoly: `alg` is \"lin\" or \"poly\", not \"{s}\""

/-- `hybridAutomaton.reachSoundPoly`: `RegionAutomaton.reachFloat`, the reach over polynomial
zonotopes with polytopes and level sets as guards and invariants, that holds every run up to
`tFinal`; `branches` as `reachSound`, the sets polynomial zonotopes. -/
def handleHybridAutomatonReachSoundPoly (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reachSoundPoly" req ["n", "locations", "startLoc", "R0", "tStart", "tFinal", "alg",
    "tensorOrder", "errorOrder", "intermediateOrder", "redFactor", "rootSteps", "taylorTerms",
    "zonotopeOrder", "p", "piSteps", "steps", "tol", "enlarge", "rounds", "finalLoc",
    "guardIntersect", "enclose", "guardOrder", "box", "fmPasses", "checkFlow", "guardSplit",
    "fuel", "k"]
  let n ← natField req "n"
  -- every location with its own time step
  let ls ← (← arrField req "locations").mapM fun j => do
    pure (← aux_regionLocation dops n j,
      ← dops.readExact "timeStep" (← scalarField j "timeStep"))
  match ls.toList with
  | [] => throw "reachSoundPoly: no location"
  | (ℓ₀, Δ₀) :: _ =>
    let HA : RegionAutomaton Nat 𝕋 n := ⟨fun i => (ls[i]?.map (·.1)).getD ℓ₀⟩
    -- the options, `enlarge` CORA's double 1.1 and `tol` 0 when absent
    let finalLoc ← aux_natOr req "finalLoc" ls.size
    let basis ← aux_encloseBases n req
    let scalarOr := fun (name : String) (a e : Int) => match fieldOpt req name with
      | some _ => do dops.readExact name (← scalarField req name)
      | none => dops.readExact name (.dy ⟨a, e⟩)
    -- off when absent: the statement then covers stays of length zero before a jump
    let checkFlow ← match fieldOpt req "checkFlow" with
      | some j => j.getBool?
      | none => pure false
    let options : RegionOptions Nat 𝕋 n :=
      { Δt := fun i => (ls[i]?.map (·.2)).getD Δ₀, η := ← natField req "taylorTerms",
        ρ := ← natField req "zonotopeOrder", step := ← aux_polyStepMethod dops req,
        enlarge := ← scalarOr "enlarge" 2476979795053773 (-51),
        rounds := ← aux_natOr req "rounds" 100, p := ← natField req "p",
        k := ← aux_natOr req "piSteps" 8, roots := ← aux_natOr req "steps" 60,
        tol := ← scalarOr "tol" 0 0, order := hashedColumnOrder #[],
        tFinal := ← dops.readExact "tFinal" (← scalarField req "tFinal"),
        final := fun i => i == finalLoc, checkFlow, method := ← aux_guardMethod req,
        basis := fun _ => basis, fuel := ← aux_natOr req "fuel" 1000,
        split := ← aux_natOr req "guardSplit" 0 }
    let X₀ ← parsePolyZonotopeFixed dops.readExact n (← field req "R0")
    let tStart ← dops.readExact "tStart" (← scalarField req "tStart")
    -- the queue, and its branches
    match HA.reachFloat options tStart (← natField req "startLoc") X₀ with
    | none => throw "reachSoundPoly: a step failed (its error loop, or a box left the domain of \
        the flow), a polytope guard was not cut, or the queue did not empty in `fuel` passes"
    | some bs =>
      let time := fun t => Json.str (dops.showExact t)
      pure [("branches", Json.arr (bs.toArray.map fun b => Json.mkObj [("loc", Lean.toJson b.loc),
        ("parent", match b.parent with | some i => Lean.toJson i | none => Json.null),
        ("sets", Json.arr (b.windows.toArray.map fun w =>
          printPolyZonotope dops.showExact w.set)),
        ("times", Json.arr (b.windows.toArray.map fun w =>
          Json.arr #[time w.tlo, time w.thi]))]))]

/-- `hybridAutomaton.instantJumps`: `HybridAutomaton.instantJumps`; `targets` holds per location
the target of its instant transition, `null` without one. -/
def handleHybridAutomatonInstantJumps (req : Json) : Resp := do
  checkFields "instantJumps" req ["targets", "startLoc"]
  let targets ← (← (← field req "targets").getArr?).mapM fun v =>
    match v with
    | .null => pure none
    | _ => some <$> v.getNat?
  let L := targets.size
  if targets.any (·.any (L ≤ ·)) then throw "instantJumps: a target is no location"
  let start ← natField req "startLoc"
  if L ≤ start then throw "instantJumps: `startLoc` is no location"
  let r := HybridAutomaton.instantJumps (targets.getD · none) (L + 1) [] start
  pure [("locations", Lean.toJson r.1), ("livelock", Json.bool r.2)]

/-- Every op of `hybridAutomaton.`. -/
def hybridAutomatonOpNames : List String :=
  [ "reach", "reachSound", "reachSoundNonlinear", "reachSoundPoly", "instantJumps" ]

/-- `op` of `hybridAutomaton.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleHybridAutomatonOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "reach" => some (handleHybridAutomatonReach dops req)
  | "reachSound" => some (handleHybridAutomatonReachSound dops req)
  | "reachSoundNonlinear" => some (handleHybridAutomatonReachSoundNonlinear dops req)
  | "reachSoundPoly" => some (handleHybridAutomatonReachSoundPoly dops req)
  | "instantJumps" => some (handleHybridAutomatonInstantJumps req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
