import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachPolyTreesFloat
import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachTreesFloat
import CORALean.ContDynamics.NeurNetContrSys.Theorems.ReachPolyTreesFloatOuter
import CORALean.ContDynamics.NeurNetContrSys.Theorems.ReachTreesFloatOuter
import CORALean.ContDynamics.NeurNetContrSys.Operations.VerifyFloat
import CORALean.ContDynamics.NeurNetContrSys.Operations.SimulateRk4Float
import CORALean.ContDynamics.NeurNetContrSys.Theorems.FalsifyTreesFloatSound
import CORALean.ContDynamics.NeurNetContrSys.Theorems.CheckReachFloatSound
import CORALean.ContDynamics.NeurNetContrSysDT.Operations.SwitchedReachPolyFloat
import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.SwitchedReachPolyFloatOuter
import CORALean.Examples.Oracle.Ops.NnOps
import CORALean.Examples.Oracle.Ops.NonlinearSysOps
import CORALean.Examples.Oracle.Ops.PolyZonotopeCodec
import CORALean.Examples.Oracle.Ops.PolyZonotopeHash
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.Examples.Oracle.Ops.SpecificationOps
import CORALean.ContDynamics.NeurNetContrSys.Theorems.VerifyTreesFloatSound
import CORALean.ContDynamics.NeurNetContrSys.Theorems.VerifyPolyTreesFloatSound
import CORALean.ContDynamics.Reach.Operations.Steps
import CORALean.Global.Float.NoNaN

/-!
# The closed-loop op: CORA's `neurNetContrSys/reach` at a nonlinear plant

A control period joins the state set with the network's image of it (`aux_appendU2X`), runs the
augmented plant by `N = dt / timeStep` steps of CORA's `lin` error loop and projects the sets to
the plant's states; the plant's tree is over `x_0 … x_{n-1}` and the inputs `u_0 … u_{m+mExt-1}`,
the first `m` of which the network drives. `reach` answers the sets at the ends of the
periods (`reachTreesFloat_outer`), `reachPoly` is it on polynomial zonotopes, `reachSwitched` a
discrete-time loop whose network an advisory chooses. `verify` is CORA.cpp's verdict on supplied
verdicts (`nearest` only), `verifyReach` and `verifyReachPoly` compute them; `falsifyReach` proves
a violating run (`falsifyTreesFloat_sound`).

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       13-November-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A list of booleans of the request. -/
private def aux_bools (j : Json) : Except String (List Bool) := do
  (← j.getArr?).toList.mapM fun b => b.getBool?

/-- A box `(lo, hi)` on the wire. -/
private def aux_box (dops : DtypeOps 𝕋) {n : Nat} (b : Vec 𝕋 n × Vec 𝕋 n) : Json :=
  Json.mkObj [("lo", printVec dops.showExact b.1), ("hi", printVec dops.showExact b.2)]

/-- The bounds of an advisory on the wire: `null` where nothing complies, else `lo` and `hi`, an
absent one leaving its side open. -/
private def aux_comply (dops : DtypeOps 𝕋) (j : Json) :
    Except String (Option (Option 𝕋 × Option 𝕋)) := do
  if j.isNull then return none
  checkFields "comply" j ["lo", "hi"]
  let side := fun name => do
    if (fieldOpt j name).isNone then return none
    pure (some (← dops.readExact name (← scalarField j name)))
  pure (some (← side "lo", ← side "hi"))


/-- A specification of `specs` on the wire: `set`, a halfspace polytope, `kind`, and optionally
`window`, `{"lo", "hi"}`. -/
private def aux_spec (dops : DtypeOps 𝕋) (n : Nat) (j : Json) :
    Except String (NeurNetContrSys.VerifySpec 𝕋 n) := do
  checkFields "specs" j ["set", "kind", "window"]
  let kind ← specKindField j
  let P ← parseHPolytopeFixed dops.readExact n (← field j "set")
  let window ← match fieldOpt j "window" with
    | none => pure none
    | some w => do
      checkFields "window" w ["lo", "hi"]
      pure (some (ratOfScalar (← scalarField w "lo"), ratOfScalar (← scalarField w "hi")))
  pure ⟨window, ⟨P, kind⟩⟩

/-- The step sizes `name` of the request, a column. -/
private def aux_steps (dops : DtypeOps 𝕋) (req : Json) (name : String) :
    Except String (List 𝕋) := do
  pure (List.ofFn (← parseVecDyn dops.readExact (← field req name)).2)

/-- `dt`, `tFinal`, the step sizes of a whole period and those of the rest of the horizon, as
`Reach.periods` accepts them. Without `timeSteps`, `dt / timeStep` equal steps; without `dt` and
`tFinal`, `periods` whole periods; no rest without `lastSteps`. -/
private def aux_grid (dops : DtypeOps 𝕋) (req : Json) :
    Except String (ℚ × ℚ × List 𝕋 × List 𝕋) := do
  let rat := fun name => do pure (ratOfScalar (← scalarField req name))
  let given := (fieldOpt req "timeSteps").isSome
  let Δts ← if given then aux_steps dops req "timeSteps" else do
    let Δt ← dops.readExact "timeStep" (← scalarField req "timeStep")
    match Reach.steps 0 (← rat "dt") (ToRat.toRat Δt) with
    | none => throw "`dt` / `timeStep` is not a natural number"
    | some k => pure (List.replicate k Δt)
  if Δts.isEmpty then throw "`timeSteps` needs at least one step size"
  let dt ← if (fieldOpt req "dt").isSome then rat "dt" else pure (Δts.map ToRat.toRat).sum
  let tFinal ← if (fieldOpt req "tFinal").isSome then rat "tFinal"
    else pure ((← natField req "periods") * dt)
  let last ← if (fieldOpt req "lastSteps").isSome then aux_steps dops req "lastSteps" else pure []
  if (Reach.periods dt tFinal Δts last).isNone then
    if dt ≤ 0 then throw "`dt` must be positive"
    if given || !last.isEmpty then
      throw "`timeSteps` must sum to `dt` and `lastSteps` to the rest of `tFinal`, exactly"
    throw "`tFinal` / `dt` is not a natural number"
  pure (dt, tFinal, Δts, last)

/-- The cuts of the request, one per box that is cut, depth first. -/
private def aux_cut {n : Nat} (cuts : List Nat) (_ _ : Vec 𝕋 n) : Nat × List Nat :=
  (cuts.headD 0, cuts.tail)

/-- The reply of a computed verdict. -/
private def aux_splitRun (dops : DtypeOps 𝕋) {n : Nat}
    (run : NeurNetContrSys.SplitRun 𝕋 n (List Nat)) : List (String × Json) :=
  [("verified", Json.bool run.verified), ("reached", Lean.toJson run.reached),
    ("leaves", Json.arr (run.leaves.map (aux_box dops)).toArray)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `neurNetContrSys.reach`: `NeurNetContrSys.reachTreesFloat` over the periods of `tFinal`. -/
def handleNeurNetContrSysReach (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reach" req ["n", "m", "mExt", "f", "p", "layers", "poly_method", "X0", "U", "dt",
    "tFinal", "timeStep", "timeSteps", "lastSteps", "taylorTerms", "zonotopeOrder", "linearStep",
    "enlarge", "fuel", "sets",
    "regression_error"]
  let n ← natField req "n"
  let m ← natField req "m"
  let e ← natOrDefault req "mExt" 0
  -- the plant's trees and the network
  let fs ← (← arrField req "f").mapM (parseDynExpr dops n (m + e))
  let ⟨k, net⟩ ← parseControlNet dops "neurNetContrSys.reach" req n
  if k ≠ m then throw s!"the network gives {k} outputs, `m` is {m}"
  if h : fs.size = n then
    -- the period and the horizon, whole sums of the step sizes
    let (dt, tFinal, Δts, last) ← aux_grid dops req
    let options : LinearSys.ReachFloatOptions 𝕋 :=
      { Δt := FloatOps.zero, η := ← natField req "taylorTerms",
        ρ := ← natField req "zonotopeOrder" }
    let X0 ← parseZonotopeFixed dops.readExact n (← field req "X0")
    let U ← match fieldOpt req "U" with
      | some j => parseZonotopeFixed dops.readExact e j
      | none => pure (Zonotope.origin e)
    let enlarge ← scalarOrDefault dops req "enlarge" 2476979795053773 (-51)
    let fuel ← natOrDefault req "fuel" 10000
    -- the sets of every step, a list per period
    match NeurNetContrSys.reachTreesFloat (← natField req "p") (fun i => fs[i.val]'(h ▸ i.isLt)) net
        U options dt tFinal Δts last enlarge fuel (← parseLinearStep req) X0 with
    | none => throw "the network or a step failed, or a box of the run left the domain of the \
        dynamics"
    | some Ws =>
      if !noNaN (𝕋 := 𝕋) Ws then throw nanMsg
      let print := fun (Zs : List (Zonotope (Vec 𝕋 n))) =>
        Json.arr (Zs.toArray.map (printZonotope dops.showExact))
      let ends := ("timePoint", print (Ws.filterMap fun W => W.getLast?.map (·.2)))
      if ((fieldOpt req "sets").bind (·.getBool?.toOption)).getD false then
        pure [ends, ("timeInterval", print (Ws.flatten.map (·.1))),
          ("stepPoint", print (Ws.flatten.map (·.2)))]
      else pure [ends]
  else throw s!"`f` has {fs.size} components, expected n = {n}"

/-- `neurNetContrSys.reachPoly`: `NeurNetContrSys.reachPolyTreesFloat` over whole periods of the
steps `timeSteps` and a rest of the steps `lastSteps`; the sets of every step in turn. -/
def handleNeurNetContrSysReachPoly (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reachPoly" req ["n", "m", "mExt", "f", "p", "layers", "poly_method",
    "regression_error", "X0", "U", "dt", "tFinal", "timeSteps",
    "lastSteps", "periods", "taylorTerms", "zonotopeOrder",
    "tensorOrder", "errorOrder", "intermediateOrder", "enlarge", "fuel"]
  let n ← natField req "n"
  let m ← natField req "m"
  let e ← natOrDefault req "mExt" 0
  -- the plant's trees and the network
  let fs ← (← arrField req "f").mapM (parseDynExpr dops n (m + e))
  let ⟨k, net⟩ ← parseControlNet dops "neurNetContrSys.reachPoly" req n
  if k ≠ m then throw s!"the network gives {k} outputs, `m` is {m}"
  if h : fs.size = n then
    -- the step sizes of a period, the sets and the options
    let (dt, tFinal, Δts, last) ← aux_grid dops req
    let X0 ← parsePolyZonotopeFixed dops.readExact n (← field req "X0")
    let U ← match fieldOpt req "U" with
      | some j => parseZonotopeFixed dops.readExact e j
      | none => pure (Zonotope.origin e)
    let enlarge ← scalarOrDefault dops req "enlarge" 2476979795053773 (-51)
    let fuel ← natOrDefault req "fuel" 10000
    -- the sets of every step, a list per period
    match NeurNetContrSys.reachPolyTreesFloat (← natField req "p")
        (fun i => fs[i.val]'(h ▸ i.isLt)) net U dt tFinal Δts last
        (← natField req "taylorTerms") (← natField req "zonotopeOrder") enlarge fuel
        (hashedColumnOrder #[]) (← parseTensor3 req) X0 with
    | none => throw "the error loop of a step or the step failed (a step size must be positive), \
        or a box of the run left the domain of the dynamics"
    | some Ws =>
      if !noNaN (𝕋 := 𝕋) Ws then throw nanMsg
      let print := fun (Ps : List (PolyZonotope (Vec 𝕋 n))) =>
        Json.arr (Ps.toArray.map (printPolyZonotope dops.showExact))
      pure [("timeInterval", print (Ws.flatten.map (·.1))),
        ("timePoint", print (Ws.flatten.map (·.2)))]
  else throw s!"`f` has {fs.size} components, expected n = {n}"

/-- `neurNetContrSys.verify`: `NeurNetContrSys.verifyFloat`, CORA.cpp's verdict of verify. -/
def handleNeurNetContrSysVerify (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  dops.requireUnguaranteed "neurNetContrSys.verify"
  checkFields "verify" req ["n", "lo", "hi", "rule", "depth", "violates", "verdicts", "sens"]
  -- the box, the rule and the depth
  let n ← natField req "n"
  let lo ← parseVecFixed dops.readExact n (← field req "lo")
  let hi ← parseVecFixed dops.readExact n (← field req "hi")
  let rule ← strField req "rule"
  if rule ≠ "sensitivity" ∧ rule ≠ "widest" then
    throw s!"verify: `rule` must be sensitivity or widest, not `{rule}`"
  -- the given verdicts: the checks of the runs, the reaches and the sensitivities
  let violates ← (← arrField req "violates").toList.mapM fun k => do
    (← k.getArr?).toList.mapM aux_bools
  let verdicts ← aux_bools (← field req "verdicts")
  let sens ← (← arrField req "sens").toList.mapM fun j => do
    let d ← parseMatDyn dops.readExact j
    pure (Array.ofFn fun i : Fin d.r => Array.ofFn fun c : Fin d.c => d.M i c)
  let run := NeurNetContrSys.verifyFloat lo hi (rule == "sensitivity") (← natField req "depth")
    violates verdicts sens
  -- the run
  let violation := match run.violation with
    | some (j, k) => Json.arr #[Lean.toJson j, Lean.toJson k]
    | none => Json.arr #[]
  pure [("violation", violation), ("falsified", Json.bool run.falsified),
    ("verified", Json.bool run.verified), ("reached", Lean.toJson run.reached),
    ("verified_pieces", Lean.toJson run.verifiedPieces),
    ("max_splits", Lean.toJson run.maxSplits),
    ("boxes", Json.arr (run.boxes.map (aux_box dops)).toArray),
    ("leaves", Json.arr (run.leaves.map (aux_box dops)).toArray),
    ("cuts", Lean.toJson run.cuts)]

/-- `neurNetContrSys.verifyReach`: `NeurNetContrSys.verifyTreesFloat`, the reach of every initial
set and the check of the specifications computed here. -/
def handleNeurNetContrSysVerifyReach (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "verifyReach" req ["n", "m", "mExt", "f", "p", "layers", "poly_method", "X0", "U",
    "dt", "tFinal", "timeStep", "timeSteps", "lastSteps", "taylorTerms", "zonotopeOrder",
    "linearStep", "enlarge", "fuel", "specs", "depth", "cuts"]
  -- the plant, the network and the options, as for the reach
  let n ← natField req "n"
  let m ← natField req "m"
  let e ← natOrDefault req "mExt" 0
  -- the plant's trees and the network
  let fs ← (← arrField req "f").mapM (parseDynExpr dops n (m + e))
  let ⟨k, net⟩ ← parseControlNet dops "neurNetContrSys.reach" req n
  if k ≠ m then throw s!"the network gives {k} outputs, `m` is {m}"
  if h : fs.size = n then
    let (dt, tFinal, Δts, last) ← aux_grid dops req
    let options : LinearSys.ReachFloatOptions 𝕋 :=
      { Δt := FloatOps.zero, η := ← natField req "taylorTerms",
        ρ := ← natField req "zonotopeOrder" }
    let X0 ← parseZonotopeFixed dops.readExact n (← field req "X0")
    let U ← match fieldOpt req "U" with
      | some j => parseZonotopeFixed dops.readExact e j
      | none => pure (Zonotope.origin e)
    let enlarge ← scalarOrDefault dops req "enlarge" 2476979795053773 (-51)
    let fuel ← natOrDefault req "fuel" 10000
    -- the specifications and the splits, then every verdict computed
    let specs ← (← arrField req "specs").toList.mapM (aux_spec dops n)
    let cuts ← (← arrField req "cuts").toList.mapM fun j => j.getNat?
    pure (aux_splitRun dops (NeurNetContrSys.verifyTreesFloat (← natField req "p")
      (fun i => fs[i.val]'(h ▸ i.isLt)) net U options dt tFinal Δts last enlarge fuel
      (← parseLinearStep req) specs aux_cut (← natField req "depth") X0 cuts))
  else throw s!"`f` has {fs.size} components, expected n = {n}"

/-- `neurNetContrSys.verifyReachPoly`: `NeurNetContrSys.verifyPolyTreesFloat`, `verifyReach` on
polynomial zonotopes. -/
def handleNeurNetContrSysVerifyReachPoly (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "verifyReachPoly" req ["n", "m", "mExt", "f", "p", "layers", "poly_method",
    "regression_error", "X0", "U", "dt", "tFinal", "timeSteps",
    "lastSteps", "periods", "taylorTerms", "zonotopeOrder",
    "tensorOrder", "errorOrder", "intermediateOrder", "enlarge", "fuel", "specs", "depth", "cuts"]
  -- the plant, the network and the options, as for the reach
  let n ← natField req "n"
  let m ← natField req "m"
  let e ← natOrDefault req "mExt" 0
  let fs ← (← arrField req "f").mapM (parseDynExpr dops n (m + e))
  let ⟨k, net⟩ ← parseControlNet dops "neurNetContrSys.reachPoly" req n
  if k ≠ m then throw s!"the network gives {k} outputs, `m` is {m}"
  if h : fs.size = n then
    let (dt, tFinal, Δts, last) ← aux_grid dops req
    let X0 ← parsePolyZonotopeFixed dops.readExact n (← field req "X0")
    let U ← match fieldOpt req "U" with
      | some j => parseZonotopeFixed dops.readExact e j
      | none => pure (Zonotope.origin e)
    let enlarge ← scalarOrDefault dops req "enlarge" 2476979795053773 (-51)
    let fuel ← natOrDefault req "fuel" 10000
    -- the specifications and the splits, then every verdict computed
    let specs ← (← arrField req "specs").toList.mapM (aux_spec dops n)
    let cuts ← (← arrField req "cuts").toList.mapM fun j => j.getNat?
    pure (aux_splitRun dops (NeurNetContrSys.verifyPolyTreesFloat (← natField req "p")
      (fun i => fs[i.val]'(h ▸ i.isLt)) net U dt tFinal Δts last
      (← natField req "taylorTerms") (← natField req "zonotopeOrder") enlarge fuel
      (hashedColumnOrder #[]) (← parseTensor3 req) specs aux_cut (← natField req "depth") X0 cuts))
  else throw s!"`f` has {fs.size} components, expected n = {n}"

/-- `neurNetContrSys.reachSwitched`: `SwitchedNetLoop.reachPolyFloat`, the network of the current
advisory choosing the next one. -/
def handleNeurNetContrSysReachSwitched (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reachSwitched" req ["n", "nets", "poly_method", "regression_error", "A", "d", "b",
    "act", "comply", "watch", "X0", "advisory", "steps"]
  let n ← natField req "n"
  let watch ← natField req "watch"
  let start ← natField req "advisory"
  -- a network and the bounds per advisory
  let netsJ ← arrField req "nets"
  let K := netsJ.size
  let nets ← netsJ.mapM fun l =>
    parseControlNet dops "neurNetContrSys.reachSwitched" (req.setObjVal! "layers" l) n
  let comply ← (← arrField req "comply").mapM (aux_comply dops)
  let act ← parseVecFixed dops.readExact K (← field req "act")
  let ⟨r, A⟩ ← parseMatColsFixed dops.readExact n (← field req "A")
  if h : (nets.size = K ∧ ∀ i (hi : i < nets.size), nets[i].1 = K) ∧ comply.size = K ∧ watch < n ∧
      start < K ∧ r = n then
    -- the loop, its plant and the start set
    let L : SwitchedNetLoop 𝕋 n K :=
      { net := fun i => h.1.2 i.val (i.isLt.trans_eq h.1.1.symm) ▸
          (nets[i.val]'(i.isLt.trans_eq h.1.1.symm)).2
        A := h.2.2.2.2 ▸ A
        d := ← parseVecFixed dops.readExact n (← field req "d")
        b := ← parseVecFixed dops.readExact n (← field req "b")
        act := act
        comply := fun i => comply[i.val]'(i.isLt.trans_eq h.2.1.symm)
        watch := ⟨watch, h.2.2.1⟩ }
    let X0 ← parsePolyZonotopeFixed dops.readExact n (← field req "X0")
    match L.reachPolyFloat (← natField req "steps") X0 ⟨start, h.2.2.2.1⟩ with
    | none => throw "no advisory has the largest score on all of a state set"
    | some Rs =>
      -- a set and an advisory per step
      if !noNaN (𝕋 := 𝕋) (Rs.map (·.1)) then throw nanMsg
      pure [("timePoint", Json.arr (Rs.toArray.map (printPolyZonotope dops.showExact ·.1))),
        ("advisories", Json.arr (Rs.toArray.map fun r => Lean.toJson r.2.val))]
  else throw s!"every network gives {K} scores, `comply` has {K} entries, `A` is {n} × {n}, \
      `watch` is below {n} and `advisory` below {K}"

/-- `neurNetContrSys.checkReach`: `NeurNetContrSys.checkReachFloat` on the sets of a run from time
`0`, per step of `timeSteps` a `timeInterval` and a `timePoint` zonotope; windows exact. -/
def handleNeurNetContrSysCheckReach (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "checkReach" req ["n", "specs", "timeSteps", "X0", "sets"]
  let n ← natField req "n"
  let specs ← (← arrField req "specs").toList.mapM (aux_spec dops n)
  let Δts ← aux_steps dops req "timeSteps"
  let X0 ← parseZonotopeFixed dops.readExact n (← field req "X0")
  let sets ← (← arrField req "sets").toList.mapM fun j => do
    checkFields "checkReach" j ["timeInterval", "timePoint"]
    pure (← parseZonotopeFixed dops.readExact n (← field j "timeInterval"),
      ← parseZonotopeFixed dops.readExact n (← field j "timePoint"))
  if sets.length ≠ Δts.length then throw "checkReach: `sets` needs one entry per step"
  if Δts.any (fun Δt => ToRat.toRat Δt ≤ 0) then throw "checkReach: a step size is not positive"
  valueBool (NeurNetContrSys.checkReachFloat specs [Δts.map ToRat.toRat] X0 [sets])

/-- `neurNetContrSys.falsifyReach`: `NeurNetContrSys.falsifyTreesFloat` from the state `x0`,
which lies in the initial box `[lo, hi]` in exact arithmetic, under the external input `u`, which
lies in `[u_lo, u_hi]` where these are sent (`falsifyTreesFloat_sound_box`). -/
def handleNeurNetContrSysFalsifyReach (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "falsifyReach" req ["n", "m", "mExt", "f", "p", "layers", "poly_method", "lo", "hi",
    "x0", "u", "u_lo", "u_hi", "dt", "tFinal", "periods", "timeStep", "timeSteps", "lastSteps",
    "taylorTerms", "zonotopeOrder", "linearStep", "enlarge", "fuel", "specs"]
  -- the plant, the network and the options, as for the verdict
  let n ← natField req "n"
  let m ← natField req "m"
  let e ← natOrDefault req "mExt" 0
  let fs ← (← arrField req "f").mapM (parseDynExpr dops n (m + e))
  let ⟨k, net⟩ ← parseControlNet dops "neurNetContrSys.reach" req n
  if k ≠ m then throw s!"the network gives {k} outputs, `m` is {m}"
  if h : fs.size = n then
    let (dt, tFinal, Δts, last) ← aux_grid dops req
    let options : LinearSys.ReachFloatOptions 𝕋 :=
      { Δt := FloatOps.zero, η := ← natField req "taylorTerms",
        ρ := ← natField req "zonotopeOrder" }
    -- the start state, in the initial box as numbers
    let lo ← parseVecFixed dops.readExact n (← field req "lo")
    let hi ← parseVecFixed dops.readExact n (← field req "hi")
    let x0 ← parseVecFixed dops.readExact n (← field req "x0")
    for i in List.finRange n do
      unless ToRat.toRat (lo i) ≤ (ToRat.toRat (x0 i) : ℚ) ∧
          ToRat.toRat (x0 i) ≤ (ToRat.toRat (hi i) : ℚ) do
        throw s!"falsifyReach: `x0` is outside of the initial box in dimension {i.val}"
    let u ← match fieldOpt req "u" with
      | some j => parseVecFixed dops.readExact e j
      | none => pure (fun _ => FloatOps.zero)
    -- the input used, in the input set as numbers
    match fieldOpt req "u_lo", fieldOpt req "u_hi" with
    | some a, some b => do
      let uLo ← parseVecFixed dops.readExact e a
      let uHi ← parseVecFixed dops.readExact e b
      for i in List.finRange e do
        unless ToRat.toRat (uLo i) ≤ (ToRat.toRat (u i) : ℚ) ∧
            ToRat.toRat (u i) ≤ (ToRat.toRat (uHi i) : ℚ) do
          throw s!"falsifyReach: `u` is outside of the input set in dimension {i.val}"
    | none, none => pure ()
    | _, _ => throw "falsifyReach: `u_lo` and `u_hi` are sent together"
    let enlarge ← scalarOrDefault dops req "enlarge" 2476979795053773 (-51)
    let fuel ← natOrDefault req "fuel" 10000
    let specs ← (← arrField req "specs").toList.mapM (aux_spec dops n)
    match NeurNetContrSys.falsifyTreesFloat (← natField req "p")
        (fun i => fs[i.val]'(h ▸ i.isLt)) net x0 u options dt tFinal Δts last enlarge fuel
        (← parseLinearStep req) specs with
    | some t => pure [("falsified", Json.bool true), ("time", Json.str (toString t))]
    | none => pure [("falsified", Json.bool false)]
  else throw s!"`f` has {fs.size} components, expected n = {n}"

/-- `neurNetContrSys.simulateRk4`: `NeurNetContrSys.simulateRk4Float` of the plant's trees `f` from
`x0`, the controller given by one tree per input over the states (`ctrl`). Period `k`
consists of the next `lengths[k]` inner steps of `h` and `substeps`. -/
def handleNeurNetContrSysSimulateRk4 (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "simulateRk4" req ["n", "m", "f", "ctrl", "p", "x0", "lengths", "h", "substeps"]
  let n ← natField req "n"
  let m ← natField req "m"
  let p ← natField req "p"
  let fs ← (← arrField req "f").mapM (parseDynExpr dops n m)
  let gs ← (← arrField req "ctrl").mapM (parseDynExpr dops n 0)
  if fs.size ≠ n ∨ gs.size ≠ m then throw "simulateRk4: one tree per state and per input"
  let x0 ← parseVecFixed dops.readExact n (← field req "x0")
  let lengths ← natArrField req "lengths"
  let substeps ← natArrField req "substeps"
  let h ← parseVecFixed dops.readExact substeps.size (← field req "h")
  let steps := List.ofFn fun i : Fin substeps.size => (h i, substeps[i])
  let periods := (lengths.toList.foldl (fun (acc : List (List (𝕋 × ℕ)) × List (𝕋 × ℕ)) len =>
    (acc.2.take len :: acc.1, acc.2.drop len)) ([], steps)).1.reverse
  -- the value of a tree at a point, the lower end of its range (the value itself at `nearest`)
  let value := fun (t : DynExpr 𝕋) {k : ℕ} (x : Vec 𝕋 n) (u : Vec 𝕋 k) =>
    (DynExpr.encloseFloat p (Interval.point x) (Interval.point u) t).inf 0
  let ctrl := fun x : Vector 𝕋 n => some <| Vector.ofFn fun i : Fin m =>
    value (gs.getD i.val .zero) (fun j => x[j]) (fun j : Fin 0 => j.elim0)
  let plant := fun (u : Vector 𝕋 m) (x : Vector 𝕋 n) => some <| Vector.ofFn fun i : Fin n =>
    value (fs.getD i.val .zero) (fun j => x[j]) (fun j : Fin m => u[j])
  match NeurNetContrSys.simulateRk4Float ctrl plant periods (Vector.ofFn x0) with
  | some xs => pure [("x", Json.arr (xs.toArray.map fun x =>
      printVec dops.showExact fun i : Fin n => x[i]))]
  | none => throw "simulateRk4: a value is missing"

/-- Every op of `neurNetContrSys.`, without the prefix. -/
def neurNetContrSysOpNames : List String :=
  [ "reach", "reachPoly", "reachSwitched", "verify", "verifyReach", "verifyReachPoly",
    "checkReach", "falsifyReach", "simulateRk4" ]

/-- `op` of `neurNetContrSys.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleNeurNetContrSysOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "reach" => some (handleNeurNetContrSysReach dops req)
  | "reachPoly" => some (handleNeurNetContrSysReachPoly dops req)
  | "reachSwitched" => some (handleNeurNetContrSysReachSwitched dops req)
  | "verify" => some (handleNeurNetContrSysVerify dops req)
  | "verifyReach" => some (handleNeurNetContrSysVerifyReach dops req)
  | "verifyReachPoly" => some (handleNeurNetContrSysVerifyReachPoly dops req)
  | "checkReach" => some (handleNeurNetContrSysCheckReach dops req)
  | "falsifyReach" => some (handleNeurNetContrSysFalsifyReach dops req)
  | "simulateRk4" => some (handleNeurNetContrSysSimulateRk4 dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
