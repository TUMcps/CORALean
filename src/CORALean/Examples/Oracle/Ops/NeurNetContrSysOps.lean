import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachTreesFloat
import CORALean.ContDynamics.NeurNetContrSys.Theorems.ReachTreesFloatOuter
import CORALean.ContDynamics.NeurNetContrSys.Operations.VerifyFloat
import CORALean.Examples.Oracle.Ops.NnOps
import CORALean.Examples.Oracle.Ops.NonlinearSysOps
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.ContDynamics.Reach.Operations.Steps
import CORALean.Global.Float.NoNaN

/-!
# The closed-loop op: CORA's `neurNetContrSys/reach` at a nonlinear plant

A control period joins the state set with the network's image of it (`aux_appendU2X`), runs the
augmented plant by `N = dt / timeStep` steps of CORA's `lin` error loop (`linReachLoopFloat`) and
projects the sets to the plant's states. The plant's tree is over `x_0 … x_{n-1}` and the
inputs `u_0 … u_{m+mExt-1}`, the first `m` of which the network drives. The network is the
request's `layers` at its `poly_method`, on the zonotope; the reply is the state sets at the ends
of the periods `1 … tFinal / dt`, on request the sets of every step (`reachTreesFloat_outer`, every
dtype). `verify` is CORA.cpp's verdict (`NeurNetContrSys.verifyFloat`) with the reach verdicts, the
checks of points and the sensitivities given, at `nearest` only.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       13-November-2026
-- Last update:   22-December-2026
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


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `neurNetContrSys.reach`: `NeurNetContrSys.reachTreesFloat` over `tFinal / dt` periods. -/
def handleNeurNetContrSysReach (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reach" req ["n", "m", "mExt", "f", "p", "layers", "poly_method", "X0", "U", "dt",
    "tFinal", "timeStep", "taylorTerms", "zonotopeOrder", "linearStep", "enlarge", "fuel", "sets"]
  let n ← natField req "n"
  let m ← natField req "m"
  let e ← natOrDefault req "mExt" 0
  -- the plant's trees and the network
  let fs ← (← arrField req "f").mapM (parseDynExpr dops n (m + e))
  let ⟨k, net⟩ ← parseControlNet dops "neurNetContrSys.reach" req n
  if k ≠ m then throw s!"the network gives {k} outputs, `m` is {m}"
  if h : fs.size = n then
    -- the step, the period and the horizon, as natural numbers of steps
    let Δt ← dops.readExact "timeStep" (← scalarField req "timeStep")
    let options : LinearSys.ReachFloatOptions 𝕋 :=
      { Δt := Δt, η := ← natField req "taylorTerms", ρ := ← natField req "zonotopeOrder" }
    let dt := ratOfScalar (← scalarField req "dt")
    let tFinal := ratOfScalar (← scalarField req "tFinal")
    if (Reach.steps 0 dt (ToRat.toRat Δt)).isNone then
      throw "`dt` / `timeStep` is not a natural number"
    if (Reach.steps 0 tFinal dt).isNone then throw "`tFinal` / `dt` is not a natural number"
    let X0 ← parseZonotopeFixed dops.readExact n (← field req "X0")
    let U ← match fieldOpt req "U" with
      | some j => parseZonotopeFixed dops.readExact e j
      | none => pure (Zonotope.origin e)
    let enlarge ← scalarOrDefault dops req "enlarge" 2476979795053773 (-51)
    let fuel ← natOrDefault req "fuel" 10000
    -- the sets of every step, a list per period
    match NeurNetContrSys.reachTreesFloat (← natField req "p") (fun i => fs[i.val]'(h ▸ i.isLt)) net
        U options dt tFinal enlarge fuel (← parseLinearStep req) X0 with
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

/-- Every op of `neurNetContrSys.`, without the prefix. -/
def neurNetContrSysOpNames : List String := [ "reach", "verify" ]

/-- `op` of `neurNetContrSys.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleNeurNetContrSysOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "reach" => some (handleNeurNetContrSysReach dops req)
  | "verify" => some (handleNeurNetContrSysVerify dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
