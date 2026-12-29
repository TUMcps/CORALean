import CORALean.ContDynamics.NonlinearSys.Operations.LinearizeDistanceFloat
import CORALean.ContDynamics.NonlinearSys.Operations.OutputSetFloat
import CORALean.ContDynamics.NonlinearSys.Operations.DynExprThirdEncloseFloat
import CORALean.ContDynamics.NonlinearSys.Operations.SimulateRk4Float
import CORALean.ContDynamics.Reach.Operations.Horizon
import CORALean.ContDynamics.NonlinearSys.Operations.LinReachFloat
import CORALean.ContDynamics.NonlinearSys.Operations.ReachAlgFloat
import CORALean.ContDynamics.NonlinearSys.Operations.LinReachLoopFloat
import CORALean.ContDynamics.NonlinearSys.Operations.LinReachPolyFloat
import CORALean.ContDynamics.NonlinearSys.Operations.ReachPolyStepsFloat
import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachPolyFloatOuter
import CORALean.ContDynamics.NonlinearSys.Operations.ReachLoopFloat
import CORALean.ContDynamics.NonlinearSys.Operations.LinReachAdaptiveInit
import CORALean.ContDynamics.NonlinearSys.Operations.ReachAdaptiveFloat
import CORALean.ContDynamics.NonlinearSys.Operations.AdaptiveOrdersFloat
import CORALean.ContDynamics.NonlinearSys.Operations.LinReachPolyAdaptiveInit
import CORALean.ContDynamics.NonlinearSys.Operations.ReachPolyAdaptiveFloat
import CORALean.Examples.Oracle.Ops.PolyOpsAdaptiveOps
import CORALean.ContDynamics.LinearSys.Operations.CanonicalFloat
import CORALean.ContSet.PolyZonotope.Float.Operations.CompactFactors
import CORALean.ContDynamics.LinearSys.Operations.PolyPointFloat
import CORALean.ContDynamics.LinearSys.Operations.PolyWindowFloat
import CORALean.Examples.Oracle.Ops.PolyZonotopeCodec
import CORALean.Examples.Oracle.Ops.PolyZonotopeHash
import CORALean.ContSet.Interval.Float.Operations.Basic
import CORALean.ContSet.Interval.Float.Operations.Cos
import CORALean.ContSet.Interval.Float.Operations.Power
import CORALean.ContSet.Interval.Float.Operations.Sin
import CORALean.ContSet.Interval.Float.Operations.Sqrt
import CORALean.ContSet.Interval.Float.Operations.Times
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.ContSet.Interval.Float.Operations.Tan
import CORALean.ContSet.Interval.Float.Operations.Atan
import CORALean.ContSet.Interval.Float.Operations.Log
import CORALean.Global.Float.NoNaN
import CORALean.Specification.Instances
import CORALean.ContDynamics.NonlinearSys.Operations.DynModelFloat
import CORALean.ContDynamics.NonlinearSys.Operations.DomHull

/-!
# The nonlinear-system ops: CORA's `linReach` on a dynamics tree

The dynamics are a tree of the request (`DynExpr`); `NonlinearSys.dynModelFloat` evaluates it
over boxes and differentiates it symbolically, giving the `FloatHessModel` the float reach
definitions take. Its `Encloses`, their hypothesis, is proved for every tree
(`dynModelFloat_encloses`), on the boxes its own check accepts (`DynExpr.isRegularCheck`): the
algorithms refuse a box that leaves the domain of an operation. The ops with a
`dynModelFloat_…_outer` theorem serve every dtype, the check included at `nearest`, and so does
`polyWindow` (`polyWindowFloat_outer`, `polyPointFloat_outer`); the rest serve `nearest` only. The
ops are in `experiments/oracle/README.md`.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       09-November-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

section
variable {𝕋 : Type} [FloatOps 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A tree from its JSON: a leaf `{"x":i}`, `{"u":j}`, `{"const":scalar}`, or
`{"op":name,"args":[...]}` (`pow` with `"exponent"`). -/
private partial def aux_parse (dops : DtypeOps 𝕋) (n m : Nat) (j : Json) :
    Except String (DynExpr 𝕋) := do
  match fieldOpt j "x", fieldOpt j "u", fieldOpt j "const" with
  | some _, _, _ =>
    let i ← natField j "x"
    if i < n then pure (.x i) else throw s!"variable x_{i} with only {n} states"
  | _, some _, _ =>
    let k ← natField j "u"
    if k < m then pure (.u k) else throw s!"input u_{k} with only {m} inputs"
  | _, _, some _ => pure (.const (← dops.readExact "const" (← scalarField j "const")))
  | none, none, none =>
    let op ← strField j "op"
    let args ← (← arrField j "args").mapM (aux_parse dops n m)
    -- the arithmetic, then the functions of one argument
    match op, args.toList with
    | "add", [a, b] => pure (.add a b)
    | "sub", [a, b] => pure (.sub a b)
    | "mul", [a, b] => pure (.mul a b)
    | "div", [a, b] => pure (.div a b)
    | "neg", [a] => pure (.neg a)
    -- an integer power takes its exponent beside the argument
    | "sin", [a] => pure (.sin a)
    | "cos", [a] => pure (.cos a)
    | "exp", [a] => pure (.exp a)
    | "sqrt", [a] => pure (.sqrt a)
    | "log", [a] => pure (.log a)
    | "atan", [a] => pure (.atan a)
    | "pow", [a] =>
      match (← field j "exponent").getInt? with
      | .ok k => pure (.pow a k)
      | .error _ => throw "pow: `exponent` must be an integer"
    | "tan", [a] => pure (.tan a)
    | _, _ => throw s!"unknown operation `{op}` or wrong number of arguments"

/-- `a` as an exact fraction. -/
private def aux_ratOf : ExactScalar → ℚ
  | .dy ⟨m, e⟩ => if e ≥ 0 then (m * 2 ^ e.toNat : ℤ) else (m : ℚ) / (2 ^ (-e).toNat : ℕ)
  | .decNeg m d => (m : ℚ) / (10 ^ d : ℕ)

end

section
variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The model, the algorithm and the options shared by the two ops. -/
private def aux_setup (dops : DtypeOps 𝕋) (req : Json) :
    Except String (Σ n m : Nat, NonlinearSys.FloatHessModel 𝕋 n m × NonlinearSys.LinReachAlg ×
      LinearSys.ReachFloatOptions 𝕋) := do
  -- the dimensions, the field and the tuning
  let n ← natField req "n"
  let m ← natField req "m"
  let fs ← (← arrField req "f").mapM (aux_parse dops n m)
  if h : fs.size = n then
    let f : Fin n → DynExpr 𝕋 := fun i => fs[i.val]'(h ▸ i.isLt)
    let alg ← match fieldOpt req "alg" with
      | none => pure NonlinearSys.LinReachAlg.lin
      | some j => match j.getStr?.toOption with
        | some "lin" => pure NonlinearSys.LinReachAlg.lin
        | some "poly" => pure (NonlinearSys.LinReachAlg.poly (← natField req "errorOrder"))
        | _ => throw "`alg` must be `lin` or `poly`"
    let Δt ← dops.readExact "timeStep" (← scalarField req "timeStep")
    pure ⟨n, m, NonlinearSys.dynModelFloat (← natField req "p") n m f, alg,
      { Δt := Δt, η := ← natField req "taylorTerms", ρ := ← natField req "zonotopeOrder" }⟩
  else throw s!"`f` has {fs.size} components, expected n = {n}"

/-- The linear step of the request's `linearStep`, `reachFloatInput` when absent. -/
private def aux_linearStep (req : Json) : Except String NonlinearSys.LinearStep :=
  match fieldOpt req "linearStep" with
  | none => pure .reachFloatInput
  | some j => match j.getStr?.toOption with
    | some "reachFloatInput" => pure .reachFloatInput
    | some "closedForm" => pure .closedForm
    | _ => throw "`linearStep` must be `reachFloatInput` or `closedForm`"

/-- The error for a result holding a NaN (an overflow). -/
private def aux_nanMsg : String := "a float of the result is NaN (an overflow in the run)"

/-- What a run from the box `Ω` that returned nothing answers: that the dynamics are not defined and
smooth on the start set itself, or `msg` and that a box of the run may have left the domain. -/
private def aux_failMsg {n m : Nat} (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (Ω : Interval (Vec 𝕋 n)) (U : Zonotope (Vec 𝕋 m)) (msg : String) : String :=
  if fm.toFloatModel.domHull Ω Ω.center U then
    msg ++ ", or a box of the run left the domain of the dynamics"
  else "the start set or the input set leaves the domain of the dynamics: a divisor, or the base \
    of a negative power, may be 0, the argument of sqrt or log not positive, tan have a pole, or \
    exp is not the dtype's own"

/-- The input set, the origin of the input space when absent. -/
private def aux_input (dops : DtypeOps 𝕋) (req : Json) (m : Nat) :
    Except String (Zonotope (Vec 𝕋 m)) :=
  match fieldOpt req "U" with
  | some j => parseZonotopeFixed dops.readExact m j
  | none => pure (Zonotope.origin m)

/-- A scalar of the request, or the exact dyadic `m·2^e` (CORA's double) when absent. -/
private def aux_scalarOr (dops : DtypeOps 𝕋) (req : Json) (name : String) (m e : Int) :
    Except String 𝕋 :=
  match fieldOpt req name with
  | some _ => do dops.readExact name (← scalarField req name)
  | none => dops.readExact name (.dy ⟨m, e⟩)

/-- A natural number of the request, or `d` when absent. -/
private def aux_natOr (req : Json) (name : String) (d : Nat) : Except String Nat :=
  match fieldOpt req name with
  | some _ => natField req name
  | none => pure d

/-- Whether the request bounds the abstraction error by CORA's loop (`errorBound: "loop"`) rather
than by a checked region (`"region"`, the default). -/
private def aux_errorLoop (req : Json) : Except String Bool :=
  match fieldOpt req "errorBound" with
  | none => pure false
  | some j => match j.getStr?.toOption with
    | some "region" => pure false
    | some "loop" => pure true
    | _ => throw "`errorBound` must be `region` or `loop`"

/-- The loop's options: `enlarge` (CORA's `1.1`), `fuel` and the optional `maxError`. -/
private def aux_loopOptions (dops : DtypeOps 𝕋) (req : Json) (n : Nat) :
    Except String (𝕋 × Nat × Option (Vec 𝕋 n)) := do
  let maxError ← match fieldOpt req "maxError" with
    | some j => do pure (some (← parseVecFixed dops.readExact n j))
    | none => pure none
  pure (← aux_scalarOr dops req "enlarge" 2476979795053773 (-51), ← aux_natOr req "fuel" 10000,
    maxError)

/-- The fields the `errorBound: "loop"` form adds. -/
private def aux_loopFields : List String := ["errorBound", "enlarge", "fuel", "maxError"]

/-- The tensor order of the error in a polynomial `lin` step: none at `tensorOrder` 2 (the default),
`errorOrder` and `intermediateOrder` at 3. -/
def parseTensor3 (req : Json) : Except String (Option (ℕ × ℕ)) := do
  match ← aux_natOr req "tensorOrder" 2 with
  | 2 =>
    if (fieldOpt req "errorOrder").isSome || (fieldOpt req "intermediateOrder").isSome then
      throw "`errorOrder` and `intermediateOrder` are for `tensorOrder` 3"
    pure none
  | 3 => pure (some (← natField req "errorOrder", ← natField req "intermediateOrder"))
  | k => throw s!"`tensorOrder` must be 2 or 3, not {k}"

/-- `nonlinearSys.linReach`: one step of `FloatHessModel.linReachFloat` from `R`, or at
`errorBound: "loop"` of `linReachLoopFloat` from the last step's `abstrerr`. -/
def handleNonlinearLinReach (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "linReach" req (["n", "m", "f", "p", "alg", "errorOrder", "R", "U", "timeStep",
    "taylorTerms", "zonotopeOrder", "linearStep", "abstrerr"] ++ aux_loopFields)
  let ⟨n, m, fm, alg, options⟩ ← aux_setup dops req
  let R ← parseZonotopeFixed dops.readExact n (← field req "R")
  -- the loop form, from the last step's error; else the region form
  if ← aux_errorLoop req then
    match alg with
    | .poly _ => throw "linReach: `errorBound: loop` is served at `alg: lin` only"
    | .lin =>
      let ⟨enlarge, fuel, maxError⟩ ← aux_loopOptions dops req n
      let err ← match fieldOpt req "abstrerr" with
        | some j => parseVecFixed dops.readExact n j
        | none => pure fun _ => FloatOps.zero
      -- one step with the loop, answering the error the next step starts from
      match fm.linReachLoopFloat (← aux_input dops req m) options enlarge fuel R err maxError
          (← aux_linearStep req) with
      | none => throw (aux_failMsg fm R.interval (← aux_input dops req m)
        "linReach: the error loop failed, or the step, or `maxError` was exceeded")
      | some (Rti, Rtp, abstrerr) =>
        if !noNaN (𝕋 := 𝕋) (Rti, Rtp, abstrerr) then throw aux_nanMsg
        else pure [("timeInterval", printZonotope dops.showExact Rti),
          ("timePoint", printZonotope dops.showExact Rtp),
          ("abstrerr", printVec dops.showExact abstrerr)]
  else
    match fm.linReachFloat alg (← aux_input dops req m) options R (← aux_linearStep req) with
    | none => throw (aux_failMsg fm R.interval (← aux_input dops req m)
        "linReach: the region check, the order search or the linear step failed")
    | some (Rti, Rtp) =>
      if !noNaN (𝕋 := 𝕋) (Rti, Rtp) then throw aux_nanMsg
      else pure [("timeInterval", printZonotope dops.showExact Rti),
        ("timePoint", printZonotope dops.showExact Rtp)]

/-- `nonlinearSys.linReachPoly`: one step of `linReachPolyLoopFloat` from the polynomial zonotope
`R`, or at `reduce: true` the sets of `linReachPolyFloat`. The identifiers of the sets are
CORA's, as the README of the oracle describes. -/
def handleNonlinearLinReachPoly (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "linReachPoly" req ["n", "m", "f", "p", "R", "U", "timeStep", "taylorTerms",
    "zonotopeOrder", "abstrerr", "reduce", "enlarge", "fuel", "maxError", "tensorOrder",
    "errorOrder", "intermediateOrder"]
  let ⟨n, m, fm, _, options⟩ ← aux_setup dops req
  let R ← parsePolyZonotopeFixed dops.readExact n (← field req "R")
  let ids ← parsePolyZonotopeIds R (← field req "R")
  let ⟨enlarge, fuel, maxError⟩ ← aux_loopOptions dops req n
  let err ← match fieldOpt req "abstrerr" with
    | some j => parseVecFixed dops.readExact n j
    | none => pure fun _ => FloatOps.zero
  let reduce := ((fieldOpt req "reduce").bind (·.getBool?.toOption)).getD false
  let U ← aux_input dops req m
  -- the identifiers of the sets: the enclosure's new factor above `R`'s, then `[F] R`'s factors
  let top := ids.foldl max 0 + 1
  let idsTi := (ids.push top) ++ ids.map (top + ·)
  match fm.linReachPolyFloat U options enlarge fuel R err maxError (hashedColumnOrder #[])
      (← parseTensor3 req) with
  | none => throw (aux_failMsg fm R.zonotopeFold.interval U
        "linReachPoly: the error loop or the step failed, or `maxError` was exceeded")
  | some (S, Ti, Tp) =>
    if reduce then
      pure [("timeInterval", printPolyZonotopeIds dops.showExact Ti.1.materialise
          (usedPolyZonotopeIds S.1 Ti.2 idsTi)),
        ("timePoint", printPolyZonotopeIds dops.showExact Tp.1.materialise
          (usedPolyZonotopeIds S.2.1 Tp.2 ids)),
        ("abstrerr", printVec dops.showExact S.2.2)]
    else
      pure [("timeInterval", printPolyZonotopeIds dops.showExact S.1.materialise idsTi),
        ("timePoint", printPolyZonotopeIds dops.showExact S.2.1.materialise ids),
        ("abstrerr", printVec dops.showExact S.2.2)]

/-- The steps of `reachPoly` on the wire, each with the identifiers its sets still read: the next
step's start set is the end set, its identifiers those of that one. -/
private def aux_polySteps (dops : DtypeOps 𝕋) {n : Nat} :
    Array Nat → List (NonlinearSys.PolyReachStep 𝕋 n) → List Json
  | _, [] => []
  | ids, s :: rest =>
    -- the enclosure's new factor above the start set's, then `[F] R`'s factors
    let top := ids.foldl max 0 + 1
    let idsTi := (ids.push top) ++ ids.map (top + ·)
    let (ti, tp) := match s.kept with
      | none => (idsTi, ids)
      | some (a, b) => (usedPolyZonotopeIds s.full.1 a idsTi, usedPolyZonotopeIds s.full.2.1 b ids)
    Json.mkObj [("timeInterval", printPolyZonotopeIds dops.showExact s.Rτ ti),
      ("timePoint", printPolyZonotopeIds dops.showExact s.R tp),
      ("abstrerr", printVec dops.showExact s.full.2.2)] :: aux_polySteps dops tp rest

/-- `nonlinearSys.reachPoly`: `FloatHessModel.reachPolyStepsFloat`, `steps` steps of `lin` from the
polynomial zonotope `X0` (`reachPolyStepsFloat_outer`). -/
def handleNonlinearReachPoly (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reachPoly" req ["n", "m", "f", "p", "X0", "U", "steps", "timeStep", "taylorTerms",
    "zonotopeOrder", "enlarge", "fuel", "maxError", "tensorOrder", "errorOrder",
    "intermediateOrder"]
  let ⟨n, m, fm, _, options⟩ ← aux_setup dops req
  let X0 ← parsePolyZonotopeFixed dops.readExact n (← field req "X0")
  let ids ← parsePolyZonotopeIds X0 (← field req "X0")
  let ⟨enlarge, fuel, maxError⟩ ← aux_loopOptions dops req n
  let U ← aux_input dops req m
  match fm.reachPolyStepsFloat U options enlarge fuel maxError (hashedColumnOrder #[])
      (← parseTensor3 req) false (← natField req "steps") X0 (fun _ => FloatOps.zero) with
  | none => throw (aux_failMsg fm X0.zonotopeFold.interval U
        "reachPoly: the error loop or a step failed, or `maxError` was exceeded")
  | some ss => pure [("steps", Json.arr (aux_polySteps dops ids ss).toArray)]

/-- `nonlinearSys.reach`: `FloatHessModel.reachAlgFloat`, the windows of every step, or at
`errorBound: "loop"` `reachLoopFloat`. -/
def handleNonlinearReach (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reach" req (["n", "m", "f", "p", "alg", "errorOrder", "X0", "U", "tStart", "tFinal",
    "timeStep", "taylorTerms", "zonotopeOrder", "linearStep"] ++ aux_loopFields)
  let ⟨n, m, fm, alg, options⟩ ← aux_setup dops req
  let X0 ← parseZonotopeFixed dops.readExact n (← field req "X0")
  let tStart ← match fieldOpt req "tStart" with
    | none => pure (0 : ℚ)
    | some _ => pure (aux_ratOf (← scalarField req "tStart"))
  let params : Reach.InputParams (Zonotope (Vec 𝕋 n)) (Zonotope (Vec 𝕋 m)) ℚ :=
    { X₀ := X0, U := ← aux_input dops req m, tStart := tStart,
      -- whole steps that cover the final time
      tFinal := Reach.horizon tStart (aux_ratOf (← scalarField req "tFinal"))
        (ToRat.toRat options.Δt) }
  let step ← aux_linearStep req
  -- the windows by the loop, or by the checked region
  let res ← if ← aux_errorLoop req then
      match alg with
      | .poly _ => throw "reach: `errorBound: loop` is served at `alg: lin` only"
      | .lin =>
        let ⟨enlarge, fuel, maxError⟩ ← aux_loopOptions dops req n
        pure (fm.reachLoopFloat params options enlarge fuel maxError step)
    else pure (fm.reachAlgFloat alg params options step)
  -- every window, unless a step failed
  match res with
  | none => throw (aux_failMsg fm X0.interval params.U
        "reach: a step failed, or `timeStep` is not positive, or `tFinal` before `tStart`")
  | some Rs =>
    if !noNaN (𝕋 := 𝕋) Rs then throw aux_nanMsg
    else pure [("timeInterval", Json.arr (Rs.toArray.map (printZonotope dops.showExact)))]

/-- The `lin-adaptive` options: the request's, else CORA's (`postProcessing`, the literals of
`linReach_adaptive`); `redFactor` defaults to CORA's `0.0005`. -/
private def aux_adaptiveOptions (dops : DtypeOps 𝕋) (req : Json) (poly : Bool := false) :
    Except String (NonlinearSys.LinReachAdaptiveOptions 𝕋) := do
  let rat := fun (name : String) (d : ℚ) => match fieldOpt req name with
    | some _ => do pure (aux_ratOf (← scalarField req name))
    | none => pure d
  let zetaphi ← match fieldOpt req "zetaphi" with
    | some _ => do
      let v ← parseVecFixed dops.readExact 3 (← field req "zetaphi")
      pure v
    | none => do
      -- `'lin'`: [0.85; 0.76; 0.68], `'poly'`: [0.80; 0.75; 0.63]
      let z1 ← dops.readExact "zetaphi" (.dy (if poly then ⟨3602879701896397, -52⟩
        else ⟨7656119366529843, -53⟩))
      let z2 ← dops.readExact "zetaphi" (.dy (if poly then ⟨3, -2⟩ else ⟨3422735716801577, -52⟩))
      let z3 ← dops.readExact "zetaphi" (.dy (if poly then ⟨5674535530486825, -53⟩
        else ⟨6124895493223875, -53⟩))
      pure ![z1, z2, z3]
  -- every field: the request's, else CORA's double
  pure {
    tStart := ← rat "tStart" 0,
    tFinal := ← rat "tFinal" 0,
    taylorTerms := ← aux_natOr req "taylorTerms" 10,
    zonotopeOrder := ← aux_natOr req "zonotopeOrder" 1000,
    -- the constants of `postProcessing` and the literals of `linReach_adaptive`
    redFactor := ← aux_scalarOr dops req "redFactor"
      (if poly then 7378697629483821 else 1152921504606847) (if poly then -66 else -61),
    decrFactor := ← aux_scalarOr dops req "decrFactor" 8106479329266893 (-53),
    zetaphi := zetaphi,
    zetaK := ← aux_scalarOr dops req "zetaK" 8106479329266893 (-53),
    initFactor := ← aux_scalarOr dops req "initFactor" 5764607523034235 (-59),
    enlarge := ← aux_scalarOr dops req "enlarge" 2476979795053773 (-51),
    horizonTol := ← aux_scalarOr dops req "horizonTol" 1152921504606847 (-60),
    zeroTol := ← aux_scalarOr dops req "zeroTol" 3022314549036573 (-78),
    varphiTol := ← aux_scalarOr dops req "varphiTol" 4835703278458517 (-82),
    varphiStep := ← aux_scalarOr dops req "varphiStep" 4722366482869645 (-72),
    endTol := ← aux_scalarOr dops req "endTol" 4951760157141521 (-92),
    abortRatio := ← aux_scalarOr dops req "abortRatio" 1000000000 0,
    prec := ← natField req "p",
    fuel := ← aux_natOr req "fuel" 10000,
    linearStep := ← aux_linearStep req }

/-- The option fields every adaptive op accepts. -/
private def aux_adaptiveFields : List String :=
  ["tStart", "tFinal", "taylorTerms", "zonotopeOrder", "redFactor", "decrFactor", "zetaphi",
    "zetaK", "initFactor", "enlarge", "horizonTol", "zeroTol", "varphiTol", "varphiStep",
    "endTol", "abortRatio", "fuel", "linearStep"]

/-- The trees of the request's dynamics, with the numbers of states and inputs. -/
def parseDynTrees (dops : DtypeOps 𝕋) (req : Json) :
    Except String (Σ n _m : Nat, Fin n → DynExpr 𝕋) := do
  let n ← natField req "n"
  let m ← natField req "m"
  let fs ← (← arrField req "f").mapM (aux_parse dops n m)
  if h : fs.size = n then pure ⟨n, m, fun i => fs[i.val]'(h ▸ i.isLt)⟩
  else throw s!"`f` has {fs.size} components, expected n = {n}"

/-- The model of the request's dynamics tree. -/
def parseDynModel (dops : DtypeOps 𝕋) (req : Json) :
    Except String (Σ n m : Nat, NonlinearSys.FloatHessModel 𝕋 n m) := do
  let ⟨n, m, f⟩ ← parseDynTrees dops req
  pure ⟨n, m, NonlinearSys.dynModelFloat (← natField req "p") n m f⟩

/-- A dyadic rational as a wire scalar; a non-dyadic one is refused. -/
private def aux_showRat (q : ℚ) : Except String String :=
  let d := q.den
  if d &&& (d - 1) = 0 then
    pure (showExactDyadic ⟨q.num, -((Nat.log2 d : Nat) : Int)⟩)
  else throw s!"time {q} is not dyadic"

/-- An array of booleans of length `n`. -/
private def aux_boolsField (req : Json) (name : String) (n : Nat) :
    Except String (Fin n → Bool) := do
  let a ← arrField req name
  if a.size ≠ n then throw s!"`{name}` has {a.size} entries, expected {n}"
  let bs ← a.mapM fun j => match j.getBool? with
    | .ok b => pure b
    | .error _ => throw s!"`{name}` must hold booleans"
  pure fun i => bs.getD i.val false

/-- The state fields of a request (absent ones as `linReachAdaptiveInit` sets them). -/
private def aux_parseAdaptiveState (dops : DtypeOps 𝕋) (o : NonlinearSys.LinReachAdaptiveOptions 𝕋)
    (n : Nat) (req : Json) : Except String (NonlinearSys.LinReachAdaptiveState 𝕋 n) := do
  let R ← parseZonotopeFixed dops.readExact n (← field req "R")
  let s₀ := NonlinearSys.linReachAdaptiveInit o R
  let sc := fun (name : String) (d : 𝕋) => match fieldOpt req name with
    | some _ => do dops.readExact name (← scalarField req name)
    | none => pure d
  let vec := fun (name : String) (d : Vec 𝕋 n) => match fieldOpt req name with
    | some _ => do parseVecFixed dops.readExact n (← field req name)
    | none => pure d
  let orders ← match fieldOpt req "orders" with
    | none => pure s₀.orders
    | some _ => do
      let a ← arrField req "orders"
      if a.size ≠ n then throw s!"`orders` has {a.size} entries, expected {n}"
      let os ← a.mapM fun j => if j.isNull then pure none else match j.getNat? with
        | .ok k => pure (some k)
        | .error _ => throw "`orders` must hold naturals or null (Inf)"
      pure fun i => os.getD i.val none
  -- the step sizes so far, latest first
  let steps ← match fieldOpt req "steps" with
    | none => pure []
    | some _ => do
      let a ← arrField req "steps"
      (a.toList.mapM fun j => do
        let x ← match j.getStr? with
          | .ok _ => pure (← scalarField (Json.mkObj [("x", j)]) "x")
          | .error _ => throw "`steps` must hold scalars"
        dops.readExact "steps" x)
  -- the fields the request gives, the rest as at the first step
  pure { s₀ with
    i := ← aux_natOr req "i" 1,
    t := match fieldOpt req "t" with
      | some _ => match scalarField req "t" with
        | .ok x => aux_ratOf x
        | .error _ => o.tStart
      | none => o.tStart,
    timeStep := ← sc "timeStep" s₀.timeStep,
    finitehorizon := ← sc "finitehorizon" s₀.finitehorizon,
    varphi := ← sc "varphi" s₀.varphi,
    -- the admissible errors, the tensor order and the orders
    errAdmHorizon := ← vec "errAdmHorizon" s₀.errAdmHorizon,
    errAdmDeltatopt := ← vec "errAdmDeltatopt" s₀.errAdmDeltatopt,
    tensorOrder := ← aux_natOr req "tensorOrder" 2,
    orders := orders,
    minorder := ← aux_natOr req "minorder" 0,
    zeroWidthDim := ← match fieldOpt req "zeroWidthDim" with
      | some _ => aux_boolsField req "zeroWidthDim" n
      | none => pure s₀.zeroWidthDim,
    kappaDeltat := ← sc "kappaDeltat" s₀.kappaDeltat,
    kappaAbstrerr := ← sc "kappaAbstrerr" s₀.kappaAbstrerr,
    steps := steps }

/-- The state as response fields: the sets as `timePoint` and `timeInterval`. -/
private def aux_printAdaptiveState (dops : DtypeOps 𝕋) {n : Nat}
    (s : NonlinearSys.LinReachAdaptiveState 𝕋 n) : Except String (List (String × Json)) := do
  pure [("i", Lean.toJson s.i), ("t", Json.str (← aux_showRat s.t)),
    ("timePoint", printZonotope dops.showExact s.R),
    ("timeInterval", printZonotope dops.showExact s.Rτ),
    ("timeStep", Json.str (dops.showExact s.timeStep)),
    ("finitehorizon", Json.str (dops.showExact s.finitehorizon)),
    ("varphi", Json.str (dops.showExact s.varphi)),
    -- the tuning state
    ("errAdmHorizon", printVec dops.showExact s.errAdmHorizon),
    ("errAdmDeltatopt", printVec dops.showExact s.errAdmDeltatopt),
    ("tensorOrder", Lean.toJson s.tensorOrder),
    ("orders", Json.arr (Array.ofFn fun i : Fin n => match s.orders i with
      | some k => Lean.toJson k
      | none => Json.null)),
    ("minorder", Lean.toJson s.minorder),
    ("zeroWidthDim", Json.arr (Array.ofFn fun i : Fin n => Json.bool (s.zeroWidthDim i))),
    ("kappaDeltat", Json.str (dops.showExact s.kappaDeltat)),
    ("kappaAbstrerr", Json.str (dops.showExact s.kappaAbstrerr)),
    ("steps", Json.arr (s.steps.toArray.map fun x => Json.str (dops.showExact x)))]

/-- `nonlinearSys.reachAdaptive`: `FloatHessModel.reachAdaptiveFloat` from `R0`, at most `maxSteps`
steps: the step sizes and tensor orders, the last time-point set, and every time-interval set when
`sets` is true. -/
def handleNonlinearReachAdaptive (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reachAdaptive" req (["n", "m", "f", "p", "R0", "U", "maxSteps", "sets"] ++
    aux_adaptiveFields)
  let ⟨n, m, fm⟩ ← parseDynModel dops req
  let o ← aux_adaptiveOptions dops req
  let R0 ← parseZonotopeFixed dops.readExact n (← field req "R0")
  let U ← aux_input dops req m
  -- the run, and the sets when asked for
  let sets := match fieldOpt req "sets" with
    | some j => j.getBool?.toOption.getD false
    | none => false
  match fm.reachAdaptiveFloat U o (← aux_natOr req "maxSteps" 1000000)
      (NonlinearSys.linReachAdaptiveInit o R0) with
  | none => throw (aux_failMsg fm R0.interval U
        "reachAdaptive: a step's loop ran out of fuel")
  | some ss =>
    let last := (ss.getLast?).getD (NonlinearSys.linReachAdaptiveInit o R0)
    pure ([("steps", Json.arr (ss.toArray.map fun s => Json.str (dops.showExact s.timeStep))),
      ("tensorOrders", Json.arr (ss.toArray.map fun s => Lean.toJson s.tensorOrder)),
      ("t", Json.str (← aux_showRat last.t)),
      ("timePoint", printZonotope dops.showExact last.R)] ++
      (if sets then [("timeInterval", Json.arr (ss.toArray.map fun s =>
        printZonotope dops.showExact s.Rτ))] else []))

/-- `nonlinearSys.linReachAdaptive`: one step `FloatHessModel.linReachAdaptiveFloat` from the
state of the request, the state after it (sets unreduced). -/
def handleNonlinearLinReachAdaptive (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "linReachAdaptive" req (["n", "m", "f", "p", "U", "R", "i", "t", "timeStep",
    "finitehorizon", "varphi", "errAdmHorizon", "errAdmDeltatopt", "tensorOrder", "orders",
    "minorder", "zeroWidthDim", "kappaDeltat", "kappaAbstrerr", "steps"] ++ aux_adaptiveFields)
  let ⟨n, m, fm⟩ ← parseDynModel dops req
  let o ← aux_adaptiveOptions dops req
  let st ← aux_parseAdaptiveState dops o n req
  match fm.linReachAdaptiveFloat (← aux_input dops req m) o st with
  | none => throw (aux_failMsg fm st.R.interval (← aux_input dops req m)
        "linReachAdaptive: the step's loop ran out of fuel")
  | some s => aux_printAdaptiveState dops s

/-- `nonlinearSys.linReachAdaptivePass`: `FloatHessModel.linReachAdaptivePassFloat`, one pass at
`timeStep` from `R` and `errorAdm`. -/
def handleNonlinearLinReachAdaptivePass (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "linReachAdaptivePass" req ["n", "m", "f", "p", "U", "R", "timeStep", "taylorTerms",
    "zonotopeOrder", "tensorOrder", "errorAdm", "redFactor", "enlarge", "fuel", "linearStep"]
  let ⟨n, m, fm⟩ ← parseDynModel dops req
  let o ← aux_adaptiveOptions dops req
  let R ← parseZonotopeFixed dops.readExact n (← field req "R")
  let opts : LinearSys.ReachFloatOptions 𝕋 :=
    ⟨⟨← dops.readExact "timeStep" (← scalarField req "timeStep"), o.taylorTerms⟩, o.zonotopeOrder⟩
  let e ← parseVecFixed dops.readExact n (← field req "errorAdm")
  -- one pass, and what the tuning reads of it
  match fm.linReachAdaptivePassFloat (← aux_natOr req "tensorOrder" 2) (← aux_input dops req m)
      opts o.enlarge o.redFactor o.prec o.fuel R e o.linearStep with
  | none => throw (aux_failMsg fm R.interval (← aux_input dops req m)
        "linReachAdaptivePass: the abstraction-error loop did not converge")
  | some P => pure [("timeInterval", printZonotope dops.showExact P.Rti),
      ("timePoint", printZonotope dops.showExact P.Rtp), ("A", printMat dops.showExact P.A),
      ("xs", printVec dops.showExact P.xs), ("Rmax", printZonotope dops.showExact P.Rmax),
      ("trueError", printVec dops.showExact P.trueError),
      ("abstrerr", printVec dops.showExact P.abstrerr),
      ("Gzero", Json.arr (Array.ofFn fun i : Fin n => Json.bool (P.Gzero i)))]

/-- The `poly-adaptive` options: the `lin-adaptive` ones at `'poly'`'s defaults, and `dHused`
(`0.3`), `thirdOrderEmpty` (`false`) and `maxDepGenOrder` (`50`). -/
private def aux_polyOptions (dops : DtypeOps 𝕋) (req : Json) :
    Except String (NonlinearSys.LinReachPolyAdaptiveOptions 𝕋) := do
  pure { toLinReachAdaptiveOptions := ← aux_adaptiveOptions dops req (poly := true),
         dHused := ← aux_scalarOr dops req "dHused" 5404319552844595 (-54),
         thirdOrderEmpty := match fieldOpt req "thirdOrderEmpty" with
           | some j => j.getBool?.toOption.getD false
           | none => false,
         maxDepGenOrder := ← aux_natOr req "maxDepGenOrder" 50 }

/-- The option fields every poly-adaptive op accepts. -/
private def aux_polyFields : List String :=
  ["tStart", "tFinal", "taylorTerms", "zonotopeOrder", "redFactor", "decrFactor", "zetaphi",
    "zetaK", "initFactor", "enlarge", "horizonTol", "zeroTol", "varphiTol", "varphiStep",
    "endTol", "abortRatio", "fuel", "dHused", "thirdOrderEmpty", "maxDepGenOrder",
    "maxPolyZonoRatio"]

/-- The `poly-adaptive` state of a request: the fields it gives, the rest as at the first step. -/
private def aux_parsePolyState (dops : DtypeOps 𝕋) (o : NonlinearSys.LinReachPolyAdaptiveOptions 𝕋)
    (n : Nat) (req : Json) : Except String (NonlinearSys.LinReachPolyAdaptiveState 𝕋 n) := do
  let R ← parsePolyZonotopeFixed dops.readExact n (← field req "R")
  let s₀ := NonlinearSys.linReachPolyAdaptiveInit o R
  -- a scalar or vector of the request, else the first step's value
  let sc := fun (name : String) (d : 𝕋) => match fieldOpt req name with
    | some _ => do dops.readExact name (← scalarField req name)
    | none => pure d
  let vec := fun (name : String) (d : Vec 𝕋 n) => match fieldOpt req name with
    | some _ => do parseVecFixed dops.readExact n (← field req name)
    | none => pure d
  -- the orders `q_i`, `null` for `Inf`
  let orders ← match fieldOpt req "orders" with
    | none => pure s₀.orders
    | some _ => do
      let a ← arrField req "orders"
      if a.size ≠ n then throw s!"`orders` has {a.size} entries, expected {n}"
      let os ← a.mapM fun j => if j.isNull then pure none else match j.getNat? with
        | .ok k => pure (some k)
        | .error _ => throw "`orders` must hold naturals or null (Inf)"
      pure fun i => os.getD i.val none
  -- the step sizes so far, latest first
  let steps ← match fieldOpt req "steps" with
    | none => pure []
    | some _ => do
      (← arrField req "steps").toList.mapM fun j => do
        match j.getStr? with
        | .ok _ => dops.readExact "steps" (← scalarField (Json.mkObj [("x", j)]) "x")
        | .error _ => throw "`steps` must hold scalars"
  -- the fields the request gives, the rest as at the first step
  pure { s₀ with
    i := ← aux_natOr req "i" 1,
    t := match fieldOpt req "t" with
      | some _ => match scalarField req "t" with
        | .ok x => aux_ratOf x
        | .error _ => o.tStart
      | none => o.tStart,
    timeStep := ← sc "timeStep" s₀.timeStep,
    finitehorizon := ← sc "finitehorizon" s₀.finitehorizon,
    varphi := ← sc "varphi" s₀.varphi,
    errAdmHorizon := ← vec "errAdmHorizon" s₀.errAdmHorizon,
    errAdmDeltatopt := ← vec "errAdmDeltatopt" s₀.errAdmDeltatopt,
    orders := orders,
    minorder := ← aux_natOr req "minorder" 0,
    zeroWidthDim := ← match fieldOpt req "zeroWidthDim" with
      | some _ => aux_boolsField req "zeroWidthDim" n
      | none => pure s₀.zeroWidthDim,
    steps := steps }

/-- `nonlinearSys.linReachPolyAdaptive`: one step `FloatHessModel.linReachPolyAdaptiveFloat`
from the state of the request, the state after it (sets unreduced). -/
def handleNonlinearLinReachPolyAdaptive (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "linReachPolyAdaptive" req (["n", "m", "f", "p", "U", "R", "i", "t", "timeStep",
    "finitehorizon", "varphi", "errAdmHorizon", "errAdmDeltatopt", "orders", "minorder",
    "zeroWidthDim", "steps"] ++ aux_polyFields)
  let ⟨n, m, fm⟩ ← parseDynModel dops req
  let o ← aux_polyOptions dops req
  let st ← aux_parsePolyState dops o n req
  match fm.linReachPolyAdaptiveFloat (← aux_input dops req m) o st with
  | none => throw (aux_failMsg fm st.R.zonotopeFold.interval (← aux_input dops req m)
        "linReachPolyAdaptive: the step's loop ran out of fuel")
  -- the state after the step, its sets unreduced
  | some s => do
    if !noNaN (𝕋 := 𝕋) (s.R, s.Rτ, s.timeStep) then throw aux_nanMsg
    pure [("i", Lean.toJson s.i), ("t", Json.str (← aux_showRat s.t)),
      ("timePoint", printPolyZonotope dops.showExact s.R),
      ("timeInterval", printPolyZonotope dops.showExact s.Rτ),
      ("timeStep", Json.str (dops.showExact s.timeStep)),
      ("finitehorizon", Json.str (dops.showExact s.finitehorizon)),
      ("varphi", Json.str (dops.showExact s.varphi)),
      ("errAdmHorizon", printVec dops.showExact s.errAdmHorizon),
      ("errAdmDeltatopt", printVec dops.showExact s.errAdmDeltatopt),
      ("orders", Json.arr (Array.ofFn fun i : Fin n => match s.orders i with
        | some k => Lean.toJson k
        | none => Json.null)),
      ("minorder", Lean.toJson s.minorder),
      ("zeroWidthDim", Json.arr (Array.ofFn fun i : Fin n => Json.bool (s.zeroWidthDim i))),
      ("steps", Json.arr (s.steps.toArray.map fun x => Json.str (dops.showExact x)))]

/-- `nonlinearSys.reachPolyAdaptive`: `FloatHessModel.reachPolyAdaptiveFloat` from `R0` (a
polynomial zonotope), at most `maxSteps` steps: the step sizes, the last time-point set, and every
time-interval set when `sets` is true. -/
def handleNonlinearReachPolyAdaptive (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reachPolyAdaptive" req (["n", "m", "f", "p", "R0", "U", "maxSteps", "sets"] ++
    aux_polyFields)
  let ⟨n, m, fm⟩ ← parseDynModel dops req
  let o ← aux_polyOptions dops req
  let R0 ← parsePolyZonotopeFixed dops.readExact n (← field req "R0")
  let U ← aux_input dops req m
  let ratio ← aux_scalarOr dops req "maxPolyZonoRatio" 3602879701896397 (-56)  -- 0.05
  let sets := match fieldOpt req "sets" with
    | some j => j.getBool?.toOption.getD false
    | none => false
  match fm.reachPolyAdaptiveFloat U o ratio (← aux_natOr req "maxSteps" 1000000)
      (NonlinearSys.linReachPolyAdaptiveInit o R0) with
  | none => throw (aux_failMsg fm R0.zonotopeFold.interval U
        "reachPolyAdaptive: a step's loop ran out of fuel")
  | some ss =>
    let last := (ss.getLast?).getD (NonlinearSys.linReachPolyAdaptiveInit o R0)
    if !noNaN (𝕋 := 𝕋) (ss.map fun s => (s.R, s.Rτ, s.timeStep)) then throw aux_nanMsg
    pure ([("steps", Json.arr (ss.toArray.map fun s => Json.str (dops.showExact s.timeStep))),
      ("t", Json.str (← aux_showRat last.t)),
      ("timePoint", printPolyZonotope dops.showExact last.R)] ++
      (if sets then [("timeInterval", Json.arr (ss.toArray.map fun s =>
        printPolyZonotope dops.showExact s.Rτ))] else []))

/-- `nonlinearSys.linReachPolyAdaptivePass`: `FloatHessModel.linReachPolyAdaptivePassFloat`, one
pass at `timeStep` from the polynomial zonotope `R` and `errorAdm`. -/
def handleNonlinearLinReachPolyAdaptivePass (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "linReachPolyAdaptivePass" req ["n", "m", "f", "p", "U", "R", "timeStep",
    "taylorTerms", "zonotopeOrder", "errorAdm", "redFactor", "enlarge", "fuel"]
  let ⟨n, m, fm⟩ ← parseDynModel dops req
  let o ← aux_polyOptions dops req
  let R ← parsePolyZonotopeFixed dops.readExact n (← field req "R")
  let opts : LinearSys.ReachFloatOptions 𝕋 :=
    ⟨⟨← dops.readExact "timeStep" (← scalarField req "timeStep"), o.taylorTerms⟩, o.zonotopeOrder⟩
  let e ← parseVecFixed dops.readExact n (← field req "errorAdm")
  -- the pass, or why there is none
  match fm.linReachPolyAdaptivePassFloat (← aux_input dops req m) opts o.enlarge o.redFactor
      o.prec o.fuel R e with
  | none => throw (aux_failMsg fm R.zonotopeFold.interval (← aux_input dops req m)
        "linReachPolyAdaptivePass: the abstraction-error loop did not converge")
  | some P => do
    if !noNaN (𝕋 := 𝕋) (P.Rti, P.Rtp) then throw aux_nanMsg
    pure [("timeInterval", printPolyZonotope dops.showExact P.Rti),
      ("timePoint", printPolyZonotope dops.showExact P.Rtp), ("A", printMat dops.showExact P.A),
      ("xs", printVec dops.showExact P.xs),
      ("trueError", printVec dops.showExact P.trueError),
      ("abstrerr", printVec dops.showExact P.abstrerr),
      ("Gzero", Json.arr (Array.ofFn fun i : Fin n => Json.bool (P.Gzero i)))]

/-- `nonlinearSys.abstrErrAdaptive`: `FloatHessModel.abstrErrAdaptiveFloat` for `Rmax` at the
linearization point `xs` (`A`, `B` the model's Jacobians there), and `trueError`. -/
def handleNonlinearAbstrErrAdaptive (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  dops.requireUnguaranteed "nonlinearSys.abstrErrAdaptive"
  checkFields "abstrErrAdaptive" req ["n", "m", "f", "p", "U", "xs", "Rmax", "tensorOrder",
    "redFactor"]
  let ⟨n, m, fm⟩ ← parseDynModel dops req
  let o ← aux_adaptiveOptions dops req
  let xs ← parseVecFixed dops.readExact n (← field req "xs")
  let Rmax ← parseZonotopeFixed dops.readExact n (← field req "Rmax")
  let U ← aux_input dops req m
  -- the check the passes make before they read the model on these boxes
  unless fm.toFloatModel.domHull Rmax.interval xs U do
    throw "abstrErrAdaptive: `Rmax`, `U` or `xs` leaves the domain of the dynamics"
  let AB := fm.toFloatModel.linearizeFloat xs U.c
  let V := fm.abstrErrAdaptiveFloat (← aux_natOr req "tensorOrder" 2) AB.1 AB.2 xs Rmax U
    o.redFactor o.prec
  pure [("VerrorDyn", printZonotope dops.showExact V),
    ("trueError", printVec dops.showExact V.interval.normMag)]

/-- `nonlinearSys.ordersAdaptive`: `NonlinearSys.adaptiveOrdersFloat`, the orders `q_i` (`null` for
`Inf`) from `A`, the zero-width dimensions, the zero rows of the error and the model's Hessian at
`xs`, `u✱ = center(U)`. -/
def handleNonlinearOrdersAdaptive (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  dops.requireUnguaranteed "nonlinearSys.ordersAdaptive"
  checkFields "ordersAdaptive" req ["n", "m", "f", "p", "U", "A", "xs", "zeroWidthDim", "Gzero"]
  let ⟨n, m, fm⟩ ← parseDynModel dops req
  let ⟨r, A⟩ ← parseMatColsFixed dops.readExact n (← field req "A")
  if h : r = n then
    let xs ← parseVecFixed dops.readExact n (← field req "xs")
    let U ← aux_input dops req m
    unless fm.dom (Interval.point xs) (Interval.point U.c) do
      throw "ordersAdaptive: `xs` or the center of `U` leaves the domain of the dynamics"
    let q := NonlinearSys.adaptiveOrdersFloat (h ▸ A) (← aux_boolsField req "zeroWidthDim" n)
      (← aux_boolsField req "Gzero" n) (fm.hess (Interval.point xs) (Interval.point U.c)) 100
    pure [("orders", Json.arr (Array.ofFn fun i : Fin n => match q i with
      | some k => Lean.toJson k
      | none => Json.null))]
  else throw s!"`A` has {r} rows, expected n = {n}"

/-- `nonlinearSys.polyWindow`: `LinearSys.polyWindowFloat` of `ẋ = Ax + u`, `u ∈ V`, from `X0`
(`timeInterval`, `diff`) and `polyPointFloat` with `Vs` if given (`timePoint`), the factors that
no generator reads dropped as CORA.cpp does (`compactFactors`). -/
def handleNonlinearPolyWindow (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "polyWindow" req ["n", "A", "timeStep", "taylorTerms", "redFactor", "p", "V", "X0",
    "Vs"]
  let n ← natField req "n"
  let ⟨r, A⟩ ← parseMatColsFixed dops.readExact n (← field req "A")
  if h : r = n then
    let lin : LinearSys 𝕋 n := LinearSys.canonicalFloat (h ▸ A)
    let sc := fun (name : String) => do dops.readExact name (← scalarField req name)
    let Δt ← sc "timeStep"
    if !FloatOps.ltStrict FloatOps.zero Δt then throw "polyWindow: `timeStep` must be positive"
    let η ← natField req "taylorTerms"
    let ζ ← sc "redFactor"
    let p ← natField req "p"
    let V ← parseZonotopeFixed dops.readExact n (← field req "V")
    let X0 ← parsePolyZonotopeFixed dops.readExact n (← field req "X0")
    -- the factors that a generator reads (CORA.cpp drops the others), numbered 1, 2, ...
    let aux_printIds := fun (P₀ : PolyZonotope (Vec 𝕋 n)) =>
      let P := P₀.compactFactors
      printPolyZonotopeIds dops.showExact P (Array.ofFn fun k : Fin P.p => k.val + 1)
    let point ← match fieldOpt req "Vs" with
      | some j => do
        let Vs ← parsePolyZonotopeFixed dops.readExact n j
        pure [("timePoint", match lin.polyPointFloat Δt η ζ p V X0 Vs with
          | some P => aux_printIds P
          | none => Json.null)]
      | none => pure []
    match lin.polyWindowFloat Δt η ζ p V X0 with
    | none => pure ([("timeInterval", Json.null), ("diff", Json.null)] ++ point)
    | some W => pure ([("timeInterval", aux_printIds W.1),
        ("diff", aux_printIds W.2)] ++ point)
  else throw s!"`A` has {r} rows, expected n = {n}"

/-- `nonlinearSys.optimalDeltatAdaptive`: `NonlinearSys.optimalDeltatAdaptiveFloat`. -/
def handleNonlinearOptimalDeltatAdaptive (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  dops.requireUnguaranteed "nonlinearSys.optimalDeltatAdaptive"
  checkFields "optimalDeltatAdaptive" req ["p", "decrFactor", "redFactor", "rR", "rerr1", "deltat",
    "varphimin", "zetaP"]
  let o ← aux_adaptiveOptions dops req
  let sc := fun (name : String) => do dops.readExact name (← scalarField req name)
  valueScalar dops.showExact (NonlinearSys.optimalDeltatAdaptiveFloat o.prec o.decrFactor
    o.redFactor (← sc "rR") (← sc "rerr1") (← sc "deltat") (← sc "varphimin") (← sc "zetaP"))

/-- `nonlinearSys.varphiTotalAdaptive`: `NonlinearSys.varphiTotalFloat`. -/
def handleNonlinearVarphiTotalAdaptive (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  dops.requireUnguaranteed "nonlinearSys.varphiTotalAdaptive"
  checkFields "varphiTotalAdaptive" req ["p", "varphi", "varphiLim", "prev", "curr", "decrFactor"]
  let o ← aux_adaptiveOptions dops req
  let sc := fun (name : String) => do dops.readExact name (← scalarField req name)
  valueScalar dops.showExact (NonlinearSys.varphiTotalFloat o.prec (← sc "varphi")
    (← sc "varphiLim") (← sc "prev") (← sc "curr") o.decrFactor)

/-- `nonlinearSys.varphiEstAdaptive`: `NonlinearSys.varphiEstFloat`. -/
def handleNonlinearVarphiEstAdaptive (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  dops.requireUnguaranteed "nonlinearSys.varphiEstAdaptive"
  checkFields "varphiEstAdaptive" req ["n", "p", "horizon", "deltat", "abstrerrH", "abstrerr",
    "decrFactor", "mask", "minorder", "varphiTol", "varphiStep", "fuel"]
  let n ← natField req "n"
  let o ← aux_adaptiveOptions dops req
  let sc := fun (name : String) => do dops.readExact name (← scalarField req name)
  valueScalar dops.showExact (NonlinearSys.varphiEstFloat o.prec (← sc "horizon") (← sc "deltat")
    (← parseVecFixed dops.readExact n (← field req "abstrerrH"))
    (← parseVecFixed dops.readExact n (← field req "abstrerr")) o.decrFactor
    (← aux_boolsField req "mask" n) (← natField req "minorder") o.varphiTol o.varphiStep o.fuel)

/-- `nonlinearSys.thirdOrder`: the ranges of the third derivatives of every component over `X × U`,
`DynExpr.thirdEncloseFloat` for the variables `j ≤ k ≤ l`, `null` where a tree is not smooth. -/
def handleNonlinearThirdOrder (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "thirdOrder" req ["n", "m", "f", "p", "X", "U"]
  let n ← natField req "n"
  let m ← natField req "m"
  let p ← natField req "p"
  let fs ← (← arrField req "f").mapM (aux_parse dops n m)
  let X ← parseIntervalVecFixed dops.readExact n (← field req "X")
  let U ← parseIntervalVecFixed dops.readExact m (← field req "U")
  -- the variables in ascending order, the last one fastest
  let ids := (List.range (n + m)).flatMap fun j => (List.range' j (n + m - j)).flatMap fun k =>
    (List.range' k (n + m - k)).map fun l => (j, k, l)
  pure [("T", Json.arr (fs.map fun f => Json.arr (ids.toArray.map fun (j, k, l) =>
    match f.thirdEncloseFloat p X U j k l with
    | none => Json.null
    | some I => printIntervalVec dops.showExact I)))]

/-- `nonlinearSys.outputSet`: `NonlinearSys.outputSetFloat` of the output trees `g` over the sets
`R` and `U`; `null` where a tree is not certified smooth. -/
def handleNonlinearOutputSet (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "outputSet" req ["n", "m", "g", "p", "R", "U"]
  let n ← natField req "n"
  let m ← natField req "m"
  let gs ← (← arrField req "g").mapM (aux_parse dops n m)
  let R ← parseZonotopeFixed dops.readExact n (← field req "R")
  let U ← parseZonotopeFixed dops.readExact m (← field req "U")
  match NonlinearSys.outputSetFloat (← natField req "p") (fun i : Fin gs.size => gs[i]) R U with
  | none => pure [("Y", Json.null)]
  | some Y => pure [("Y", printZonotope dops.showExact Y)]

/-- `nonlinearSys.linearizeDistance`: `NonlinearSys.linearizeDistanceFloat` of the computed value
`f0` and Jacobians `A`, `B` of the trees at `(x, u)`; `null` where a tree is not certified
smooth. -/
def handleNonlinearLinearizeDistance (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "linearizeDistance" req ["n", "m", "f", "p", "x", "u", "f0", "A", "B"]
  let n ← natField req "n"
  let m ← natField req "m"
  let fs ← (← arrField req "f").mapM (aux_parse dops n m)
  if h : fs.size = n then
    let x ← parseVecFixed dops.readExact n (← field req "x")
    let u ← parseVecFixed dops.readExact m (← field req "u")
    let f₀ ← parseVecFixed dops.readExact n (← field req "f0")
    let ⟨rA, A⟩ ← parseMatColsFixed dops.readExact n (← field req "A")
    let ⟨rB, B⟩ ← parseMatColsFixed dops.readExact m (← field req "B")
    if hr : rA = n ∧ rB = n then
      match NonlinearSys.linearizeDistanceFloat (← natField req "p")
          (fun i => fs[i.val]'(h ▸ i.isLt)) x u f₀ (hr.1 ▸ A) (hr.2 ▸ B) with
      | none => pure [("d", Json.null)]
      | some d => pure [("d", Json.str (dops.showExact d))]
    else throw s!"linearizeDistance: `A` and `B` need {n} rows"
  else throw s!"`f` has {fs.size} components, expected n = {n}"

/-- `nonlinearSys.simulateRk4`: `NonlinearSys.simulateRk4Float` of the trees `f` from `x0` under the
constant input `u`, a slope being the lower end of `DynExpr.encloseFloat` at the point (the value
itself at `nearest`). -/
def handleNonlinearSimulateRk4 (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "simulateRk4" req ["n", "m", "f", "p", "x0", "u", "h", "substeps", "steps"]
  let n ← natField req "n"
  let m ← natField req "m"
  let p ← natField req "p"
  let fs ← (← arrField req "f").mapM (aux_parse dops n m)
  if fs.size ≠ n then throw "simulateRk4: one tree per state"
  let x0 ← parseVecFixed dops.readExact n (← field req "x0")
  let u ← parseVecFixed dops.readExact m (← field req "u")
  let h ← dops.readExact "h" (← scalarField req "h")
  let slope := fun x : Vector 𝕋 n => some <| Vector.ofFn fun i : Fin n =>
    (DynExpr.encloseFloat p (Interval.point fun j : Fin n => x[j]) (Interval.point u)
      (fs.getD i.val .zero)).inf 0
  match NonlinearSys.simulateRk4Float slope h (← natField req "substeps")
      (← natField req "steps") (Vector.ofFn x0) with
  | some xs => pure [("x", Json.arr (xs.toArray.map fun x =>
      printVec dops.showExact fun i : Fin n => x[i]))]
  | none => throw "simulateRk4: a slope is missing"

/-- A tree from its JSON: the states `x_i`, `i < n`, and the inputs `u_j`, `j < m`. -/
def parseDynExpr (dops : DtypeOps 𝕋) (n m : Nat) (j : Json) : Except String (DynExpr 𝕋) :=
  aux_parse dops n m j

/-- A wire scalar as an exact fraction. -/
def ratOfScalar (x : ExactScalar) : ℚ := aux_ratOf x

/-- The request's `linearStep`. -/
def parseLinearStep (req : Json) : Except String NonlinearSys.LinearStep := aux_linearStep req

/-- The error for a result holding a NaN. -/
def nanMsg : String := aux_nanMsg

/-- A scalar of the request, or the exact dyadic `m·2^e` when absent. -/
def scalarOrDefault (dops : DtypeOps 𝕋) (req : Json) (name : String) (m e : Int) :
    Except String 𝕋 :=
  aux_scalarOr dops req name m e

/-- A natural number of the request, or `d` when absent. -/
def natOrDefault (req : Json) (name : String) (d : Nat) : Except String Nat :=
  aux_natOr req name d

/-- Every op of this file, without the `nonlinearSys.` prefix. -/
def nonlinearSysOpNames : List String := [ "linReach", "linReachPoly", "reach", "reachAdaptive",
  "reachPoly",
  "reachPolyAdaptive", "linReachPolyAdaptive", "linReachPolyAdaptivePass",
  "linReachAdaptive", "linReachAdaptivePass", "abstrErrAdaptive", "optimalDeltatAdaptive",
  "varphiTotalAdaptive", "varphiEstAdaptive", "ordersAdaptive", "polyOps", "polyWindow",
  "thirdOrder", "simulateRk4", "outputSet", "linearizeDistance" ]

/-- `op` of `nonlinearSys.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleNonlinearSysOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "linReach" => some (handleNonlinearLinReach dops req)
  | "simulateRk4" => some (handleNonlinearSimulateRk4 dops req)
  | "linReachPoly" => some (handleNonlinearLinReachPoly dops req)
  | "reachPoly" => some (handleNonlinearReachPoly dops req)
  | "reach" => some (handleNonlinearReach dops req)
  | "reachAdaptive" => some (handleNonlinearReachAdaptive dops req)
  | "reachPolyAdaptive" => some (handleNonlinearReachPolyAdaptive dops req)
  | "linReachPolyAdaptive" => some (handleNonlinearLinReachPolyAdaptive dops req)
  | "linReachPolyAdaptivePass" => some (handleNonlinearLinReachPolyAdaptivePass dops req)
  | "linReachAdaptive" => some (handleNonlinearLinReachAdaptive dops req)
  | "linReachAdaptivePass" => some (handleNonlinearLinReachAdaptivePass dops req)
  -- the parts of a pass: the abstraction error, the tuning formulas, the orders, the linear step
  | "abstrErrAdaptive" => some (handleNonlinearAbstrErrAdaptive dops req)
  | "optimalDeltatAdaptive" => some (handleNonlinearOptimalDeltatAdaptive dops req)
  | "varphiTotalAdaptive" => some (handleNonlinearVarphiTotalAdaptive dops req)
  | "varphiEstAdaptive" => some (handleNonlinearVarphiEstAdaptive dops req)
  | "ordersAdaptive" => some (handleNonlinearOrdersAdaptive dops req)
  -- CORA.cpp's operations of polynomial zonotopes for poly-adaptive
  | "polyOps" => some (handlePolyOpsAdaptive dops req)
  | "polyWindow" => some (handleNonlinearPolyWindow dops req)
  | "outputSet" => some (handleNonlinearOutputSet dops req)
  | "linearizeDistance" => some (handleNonlinearLinearizeDistance dops req)
  | "thirdOrder" => some (handleNonlinearThirdOrder dops req)
  | _ => none

end

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
