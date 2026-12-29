import CORALean.ContDynamics.LinearSys.Operations.CanonicalFloat
import CORALean.ContDynamics.LinearSys.Operations.SampledDistanceFloat
import CORALean.HybridDynamics.Operations.TrajectoryErrorFloat
import CORALean.ContDynamics.LinearSys.Operations.SimulateExact
import CORALean.ContDynamics.LinearSys.Operations.SplitStateMatrix
import CORALean.ContDynamics.LinearSys.Operations.ReachStandardPolySoundFloat
import CORALean.Examples.Oracle.Ops.SteeringOps
import CORALean.Examples.Oracle.Ops.PolyZonotopeCodec
import CORALean.ContDynamics.LinearSys.MatExp.Operations.AdmissibleOrderFloat
import CORALean.Examples.Oracle.Ops.InitReachOps
import CORALean.Examples.Oracle.Ops.LinErrorBoundOps
import CORALean.Examples.Oracle.Ops.ReachAdaptiveOps
import CORALean.Examples.Oracle.Ops.StandardStepsOps
import CORALean.Examples.Oracle.Ops.ReachInnerOps
import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpEnclosureFuelFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpRemainderEntrywiseFloat
import CORALean.ContDynamics.LinearSys.Operations.TaylorMatricesFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.BalanceScalesFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.VerifyCorrectionInputFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.VerifyCorrectionStateFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpBallFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.EnergyGrowthFloat
import CORALean.ContDynamics.LinearSys.Operations.VerifySupportReducedFloat
import CORALean.ContDynamics.LinearSys.Operations.VerifyZonotopePassFloat
import CORALean.ContDynamics.LinearSys.Operations.VerifyZonotopeRunFloat
import CORALean.ContDynamics.LinearSys.Operations.VerifyKrylovPassFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.IntervalConstCorrectionMatrixEntrywiseFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.IntervalCorrectionMatrixEntrywiseFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.IntervalCorrectionMatrixFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.NormUpperBoundFloat
import CORALean.ContDynamics.LinearSys.Operations.CanonicalFormFloat
import CORALean.ContDynamics.LinearSys.Operations.ErrorSolutionAdaptiveFloat
import CORALean.ContDynamics.LinearSys.Operations.ExpIntervalFloat
import CORALean.ContDynamics.LinearSys.Operations.InputSolutionFloat
import CORALean.ContDynamics.LinearSys.Operations.IsCanonicalFormFloat
import CORALean.ContDynamics.LinearSys.Operations.OneStepMoved
import CORALean.ContDynamics.LinearSys.Operations.OneStepClosedFormMoved
import CORALean.ContDynamics.LinearSys.Operations.ReachAdaptiveSoundFloat
import CORALean.ContDynamics.LinearSys.Operations.ReachStandardSoundFloat
import CORALean.ContDynamics.LinearSys.Operations.ReachFloat
import CORALean.ContDynamics.Reach.Operations.Horizon
import CORALean.ContDynamics.LinearSys.Operations.ReachKrylovFloat
import CORALean.ContDynamics.LinearSys.Operations.ReachKrylovSoundFloat
import CORALean.ContDynamics.LinearSys.Operations.ReachFloatInput
import CORALean.ContDynamics.LinearSys.Operations.ReachStepkWrappingFreeFloat
import CORALean.ContDynamics.LinearSys.Operations.ReachWrappingFreeFloat
import CORALean.ContDynamics.LinearSys.Operations.ReachWrappingFreeFloatInput
import CORALean.ContDynamics.LinearSys.Operations.TimeIntervalFloat
import CORALean.ContDynamics.LinearSys.Operations.TimePointStepFloat
import CORALean.ContDynamics.OutputEq.Operations.OutputSetNoise
import CORALean.ContSet.Zonotope.Float.Instances
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.Specification.Instances

/-!
# The linear-system ops: CORA's `linearSys` methods

Thin adapters over the float definitions `references/coverage/contDynamics/linearSys.md` links.
A system is `{"A","B","c","C","D","k","E","F"}` (`ẋ = Ax + Bu + c + Ew`, `y = Cx + Du + k +
Fv`), `A` square and the rest optional: `B`, `E` no columns, `C` the identity, `c`, `k` zero.
Sets are zonotopes `{"c","G","E"}`, `timeStep`, `taylorTerms`, `zonotopeOrder` CORA's names.
`reach` takes `linAlg` `standard` or `wrapping-free`; with `U` or `c` it runs the input variant;
`verifyKrylovPass`, `reachKrylovSound` take CORA.cpp's tuning. A certificate is `P`, `L`, `a` and
`growth`, of `A'` for `verifyKrylovPass` and of `A` for the other ops.
Not served: `verify`, `initReach_adaptive`, `trajectoryError`, `linearSysDT`.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the system, or an error message
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       02-November-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

/-- A linear system whose state dimension is a runtime value. -/
structure DynLinearSys (𝕋 : Type) where
  n : Nat
  sys : LinearSys 𝕋 n

section

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The identity matrix of the dtype. -/
private def aux_eye (d : Nat) : Mat 𝕋 d d :=
  fun i j => if i = j then FloatOps.one else FloatOps.zero

/-- `req`'s matrix `name` of `r` rows if present, its column count read off; none if absent. -/
private def aux_rows (dops : DtypeOps 𝕋) (req : Json) (name : String) (r : Nat) :
    Except String (Option (Σ c : Nat, Mat 𝕋 r c)) :=
  match fieldOpt req name with
  | none => pure none
  | some j => do pure (some (← parseMatRowsFixed dops.readExact r j))

/-- `req`'s vector `name` of length `d`, zero if absent. -/
private def aux_vec (dops : DtypeOps 𝕋) (req : Json) (name : String) (d : Nat) :
    Except String (Vec 𝕋 d) :=
  match fieldOpt req name with
  | none => pure fun _ => FloatOps.zero
  | some j => parseVecFixed dops.readExact d j

/-- A zero matrix. -/
private def aux_zeros (r c : Nat) : Mat 𝕋 r c := fun _ _ => FloatOps.zero

/-- Whether the exact-scalar matrix field `name` holds a nonzero entry. -/
private def aux_nonzero (req : Json) (name : String) : Except String Bool :=
  match fieldOpt req name with
  | none => pure false
  | some j => do
    let d ← parseMatScalarDyn j
    pure (!(d.data.all ExactScalar.isZero))

/-- `a / b` of two exact scalars as an exact fraction. -/
private def aux_ratOf : ExactScalar → ℚ
  | .dy ⟨m, e⟩ => if e ≥ 0 then (m * 2 ^ e.toNat : ℤ) else (m : ℚ) / (2 ^ (-e).toNat : ℕ)
  | .decNeg m d => (m : ℚ) / (10 ^ d : ℕ)

/-- The end of the whole steps that cover `tFinal` (`Reach.horizon`). -/
private def aux_horizon (tStart tFinal timeStep : ℚ) : Except String ℚ := do
  if timeStep ≤ 0 then throw "reach: `timeStep` must be positive"
  if tFinal < tStart then throw "reach: `tFinal` must not be before `tStart`"
  pure (Reach.horizon tStart tFinal timeStep)

/-- A zonotope list as the response array. -/
private def aux_zs (dops : DtypeOps 𝕋) {n : Nat} (l : List (Zonotope (Vec 𝕋 n))) : Json :=
  Json.arr (l.toArray.map (printZonotope dops.showExact))

/-- A set of the dimension `n` in field `name`. -/
private def aux_zono (dops : DtypeOps 𝕋) (req : Json) (name : String) (n : Nat) :
    Except String (Zonotope (Vec 𝕋 n)) := do
  parseZonotopeFixed dops.readExact n (← field req name)

/-- `Δt` read exactly into the dtype, the time grid unchanged. -/
private def aux_timeStep (dops : DtypeOps 𝕋) (req : Json) : Except String 𝕋 := do
  match dops.readExact "timeStep" (← scalarField req "timeStep") with
  | .ok v => pure v
  | .error _ => throw s!"timeStep is not exactly representable in {dops.label}, the time grid \
    would change"

/-- A scalar field read exactly into the dtype. -/
private def aux_scalar (dops : DtypeOps 𝕋) (req : Json) (name : String) : Except String 𝕋 := do
  dops.readExact name (← scalarField req name)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The system of the request: `A` square, `B`, `c`, `C`, `D`, `k`, `E`, `F` optional. -/
def parseLinearSys (dops : DtypeOps 𝕋) (req : Json) : Except String (DynLinearSys 𝕋) := do
  let dA ← parseMatDyn dops.readExact (← field req "A")
  if hA : dA.r = dA.c then
    let n := dA.r
    let A : Mat 𝕋 n n := cast (congrArg (Mat 𝕋 dA.r) hA.symm) dA.M
    let c ← aux_vec dops req "c" n
    let Bo ← aux_rows dops req "B" n
    let C ← match fieldOpt req "C" with
      | none => pure ⟨n, aux_eye n⟩
      | some j => parseMatColsFixed dops.readExact n j
    -- `D` has the rows of `C`
    let Do ← aux_rows dops req "D" C.1
    -- the input dimension: that of `B`, else of `D`, else none
    let m := match Bo, Do with
      | some B, _ => B.1
      | none, some D => D.1
      | none, none => 0
    let B : Mat 𝕋 n m := match Bo with
      | some B => if h : B.1 = m then cast (congrArg (Mat 𝕋 n) h) B.2 else aux_zeros n m
      | none => aux_zeros n m
    let D : Mat 𝕋 C.1 m := match Do with
      | some D => if h : D.1 = m then cast (congrArg (Mat 𝕋 C.1) h) D.2 else aux_zeros C.1 m
      | none => aux_zeros C.1 m
    if let some B' := Bo then
      if B'.1 ≠ m then throw "`B` and `D` disagree on the input dimension"
    if let some D' := Do then
      if D'.1 ≠ m then throw "`B` and `D` disagree on the input dimension"
    -- the output offset, the disturbance and the noise matrices, empty by default
    let k ← aux_vec dops req "k" C.1
    let Eo ← aux_rows dops req "E" n
    let Fo ← aux_rows dops req "F" C.1
    let E : Σ r : Nat, Mat 𝕋 n r := Eo.getD ⟨0, aux_zeros n 0⟩
    let F : Σ s : Nat, Mat 𝕋 C.1 s := Fo.getD ⟨0, aux_zeros C.1 0⟩
    pure ⟨n, ⟨m, C.1, E.1, F.1, A, B, c, C.2, D, k, E.2, F.2⟩⟩
  else throw s!"`A` must be square, not {dA.r}×{dA.c}"

/-- `sys` as the wire system. -/
def printLinearSys (showD : 𝕋 → String) {n : Nat} (sys : LinearSys 𝕋 n) : Json :=
  Json.mkObj
    [ ("A", printMat showD sys.A), ("B", printMat showD sys.B), ("c", printVec showD sys.c),
      ("C", printMat showD sys.C), ("D", printMat showD sys.D), ("k", printVec showD sys.k),
      ("E", printMat showD sys.E), ("F", printMat showD sys.F) ]

/-- `linearSys.reach`: the time-point and time-interval sets, `linAlg` `standard`
(`reachFloat`, `reachFloatInput`) or `wrapping-free` (`reachWrappingFreeFloat`, `...Input`). -/
def handleLinearSysReachOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reach" req
    ["A", "B", "c", "C", "D", "k", "E", "F", "X0", "U", "tStart", "tFinal", "timeStep",
      "taylorTerms", "zonotopeOrder", "linAlg"]
  let d ← parseLinearSys dops req
  let sys := d.sys
  let X0 ← aux_zono dops req "X0" d.n
  let wrappingFree ← match fieldOpt req "linAlg" with
    | none => pure false
    | some j => match j.getStr?.toOption with
      | some "standard" => pure false
      | some "wrapping-free" => pure true
      | _ => throw "reach: `linAlg` must be `standard` or `wrapping-free`"
  -- the horizon, whole steps, exactly
  let tStart ← match fieldOpt req "tStart" with
    | none => pure (0 : ℚ)
    | some _ => pure (aux_ratOf (← scalarField req "tStart"))
  let Δt ← aux_timeStep dops req
  let tFinal ← aux_horizon tStart (aux_ratOf (← scalarField req "tFinal"))
    (aux_ratOf (← scalarField req "timeStep"))
  let options : LinearSys.ReachFloatOptions 𝕋 :=
    { Δt := Δt, η := ← natField req "taylorTerms", ρ := ← natField req "zonotopeOrder" }
  -- an input set, or a nonzero offset `c`, is the input variant
  let hasInput := (fieldOpt req "U").isSome || (← aux_nonzero req "c")
  let fail : String := "reach: no admissible Taylor order was found for this timeStep"
  if hasInput then
    -- the input variant, the zero input set if only `c` drives it
    let U ← match fieldOpt req "U" with
      | some j => parseZonotopeFixed dops.readExact sys.m j
      | none => pure (Zonotope.origin (𝕋 := 𝕋) sys.m)
    let params : Reach.InputParams (Zonotope (Vec 𝕋 d.n)) (Zonotope (Vec 𝕋 sys.m)) ℚ :=
      { X₀ := X0, U := U, tStart := tStart, tFinal := tFinal }
    if wrappingFree then
      match LinearSys.reachWrappingFreeFloatInput sys params options with
      | none => throw fail
      | some Rti => pure [("timeInterval", aux_zs dops Rti)]
    else
      match LinearSys.reachFloatInput sys params options with
      | none => throw fail
      | some (Rti, Rtp) =>
        pure [("timePoint", aux_zs dops Rtp), ("timeInterval", aux_zs dops Rti)]
  else
    -- no input: the homogeneous run
    let params : Reach.Params (Zonotope (Vec 𝕋 d.n)) ℚ :=
      { X₀ := X0, tStart := tStart, tFinal := tFinal }
    if wrappingFree then
      match LinearSys.reachWrappingFreeFloat sys params options with
      | none => throw fail
      | some Rti => pure [("timeInterval", aux_zs dops Rti)]
    else
      match LinearSys.reachFloat sys params options with
      | none => throw fail
      | some (Rti, Rtp) =>
        pure [("timePoint", aux_zs dops Rtp), ("timeInterval", aux_zs dops Rti)]

/-- `linearSys.canonicalForm`: `[sys, U, u, V, v] = canonicalForm(sys, U, uVec, W, V, vVec)`. -/
def handleLinearSysCanonicalForm (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  -- the system, the input, disturbance and noise sets and their offsets
  checkFields "canonicalForm" req
    ["A", "B", "c", "C", "D", "k", "E", "F", "U", "uVec", "W", "V", "vVec"]
  let d ← parseLinearSys dops req
  let sys := d.sys
  let U ← aux_zono dops req "U" sys.m
  let uVec ← parseVecFixed dops.readExact sys.m (← field req "uVec")
  let W ← aux_zono dops req "W" sys.r
  let V ← aux_zono dops req "V" sys.s
  let vVec ← parseVecFixed dops.readExact sys.s (← field req "vVec")
  -- CORA's `canonicalForm`, line by line
  let (sys', U', u', V', v') := LinearSys.canonicalFormFloat sys U uVec W V vVec
  pure [("sys", printLinearSys dops.showExact sys'), ("U", printZonotope dops.showExact U'),
    ("u", printIntervalVec dops.showExact u'), ("V", printZonotope dops.showExact V'),
    ("v", printIntervalVec dops.showExact v')]

/-- `linearSys.simulateExact`: the points `z, E z, …` of the default simulation. -/
def handleLinearSysSimulateExact (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "simulateExact" req ["E", "z", "steps"]
  let ⟨r, c, E⟩ ← parseMatDyn dops.readExact (← field req "E")
  if h : c = r then
    let z ← parseVecFixed dops.readExact r (← field req "z")
    let points := LinearSys.simulateExact (h ▸ E) z (← natField req "steps")
    pure [("points", Json.arr (points.toArray.map (printVec dops.showExact)))]
  else throw "simulateExact: `E` must be square"

/-- `linearSys.splitStateMatrix`: the sampled terms read off the first rows of the exponential. -/
def handleLinearSysSplitStateMatrix (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "splitStateMatrix" req ["S"]
  let ⟨r, c, S⟩ ← parseMatDyn dops.readExact (← field req "S")
  if h : r ≤ c then
    let S' : Mat 𝕋 r (r + (c - r)) := fun i j => S i (j.cast (by omega))
    let parts := LinearSys.splitStateMatrix S'
    pure [("A", printMat dops.showExact parts.1), ("M", printMat dops.showExact parts.2)]
  else throw "splitStateMatrix: `S` needs at least as many columns as rows"

/-- `linearSys.sampledDistance`: how far the computed first rows `S` of `e^{[A M; 0 0]Δt}` lie
from the exact ones (`LinearSys.sampledDistanceFloat`); `null` without an enclosure. -/
def handleLinearSysSampledDistance (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "sampledDistance" req ["A", "M", "timeStep", "S"]
  let ⟨n, c, A⟩ ← parseMatDyn dops.readExact (← field req "A")
  let ⟨r, q, M⟩ ← parseMatDyn dops.readExact (← field req "M")
  let ⟨r', k, S⟩ ← parseMatDyn dops.readExact (← field req "S")
  if h : c = n ∧ r = n ∧ r' = n ∧ k = n + q then
    let A' : Mat 𝕋 n n := h.1 ▸ A
    let M' : Mat 𝕋 n q := h.2.1 ▸ M
    let S' : Mat 𝕋 n (n + q) := fun i j => S (i.cast h.2.2.1.symm) (j.cast h.2.2.2.symm)
    let Δt ← aux_timeStep dops req
    match LinearSys.sampledDistanceFloat A' M' Δt S' with
    | none => pure [("d", Json.null)]
    | some d => pure [("d", Json.str (dops.showExact d))]
  else throw "sampledDistance: `A` (n×n), `M` (n×q) and `S` (n×(n+q)) do not fit"

/-- `linearSys.trajectoryError`: `LinearSys.trajectoryErrorFloat`, the error of the flow that is
constant from the start, for the times `tMin` to `tMax` and along the normal `normal`. -/
def handleLinearSysTrajectoryError (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "trajectoryError" req ["A", "f1", "f2", "u", "R", "tMin", "tMax", "tCenter", "order",
    "normal"]
  let ⟨n, c, A⟩ ← parseMatDyn dops.readExact (← field req "A")
  if h : c = n then
    let vec := fun name => do parseVecFixed dops.readExact n (← field req name)
    match (LinearSys.canonicalFloat (h ▸ A : Mat 𝕋 n n)).trajectoryErrorFloat (← vec "f1")
        (← vec "f2") (← vec "u") (← aux_zono dops req "R" n) (← aux_scalar dops req "tMin")
        (← aux_scalar dops req "tMax") (← aux_scalar dops req "tCenter") (← natField req "order")
        (← vec "normal") with
    | none => throw "trajectoryError: the remainder of the series has no enclosure"
    | some T =>
      if !noNaN (𝕋 := 𝕋) (T.error, T.coefficient, T.offset) then
        throw "trajectoryError: a float is NaN"
      else pure [("error", printZonotope dops.showExact T.error),
        ("coefficient", printIntervalVec dops.showExact T.coefficient),
        ("offset", printIntervalVec dops.showExact T.offset)]
  else throw s!"`A` must be square, got {n}×{c}"

/-- `linearSys.outputSet`: `C R + D U + k`, plus `F V` if a noise set `V` is given. -/
def handleLinearSysOutputSet (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "outputSet" req ["A", "B", "c", "C", "D", "k", "E", "F", "R", "U", "V"]
  let d ← parseLinearSys dops req
  let sys := d.sys
  let R ← aux_zono dops req "R" d.n
  let U ← aux_zono dops req "U" sys.m
  match fieldOpt req "V" with
  | none => pure [("Z", printZonotope dops.showExact (sys.outputEq.outputSet (S := 𝒵[𝕋]) R U))]
  | some j =>
    let V ← parseZonotopeFixed dops.readExact sys.s j
    pure [("Z", printZonotope dops.showExact
      (sys.outputEq.outputSetNoise (S := 𝒵[𝕋]) sys.F R U V))]

/-- `linearSys.taylorMatrices`: `[e^{AΔt}]` and the correction matrix `[F]` at order `η`, and
CORA's entrywise matrices at the admissible order `ηe`: the remainder `W`, `[F]` and `[G]`;
`null` when no order below `η + expEnclosureFuel` admits the enclosure of `e^{|A|Δt}`. -/
def handleLinearSysTaylorMatrices (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "taylorMatrices" req
    ["A", "B", "c", "C", "D", "k", "E", "F", "timeStep", "taylorTerms"]
  let d ← parseLinearSys dops req
  let Δt ← aux_timeStep dops req
  let η ← natField req "taylorTerms"
  let A := Interval.point d.sys.A
  -- the admissible order `ηe` of the enclosure of `e^{|A|Δt}`, as `oneStepClosedFormFloat`
  let B := Interval.smul Δt Δt (Interval.point (Interval.magnitudeMat A))
  let entrywise : List (String × Json) :=
    match MatExp.admissibleOrder (MatExp.normUpperBound B) η MatExp.expEnclosureFuel with
    | none => [("order", Json.null), ("W", Json.null), ("FEntrywise", Json.null),
        ("GEntrywise", Json.null)]
    | some ηe =>
      -- CORA's `E`, `F`, `G` entry by entry at `ηe`
      let W := MatExp.expRemainderEntrywise d.sys.A Δt ηe ηe
      [("order", Lean.toJson ηe), ("W", printMat dops.showExact W),
        ("FEntrywise", printIntervalMat dops.showExact
          (MatExp.intervalCorrectionMatrixEntrywise A Δt ηe W)),
        ("GEntrywise", printIntervalMat dops.showExact
          (MatExp.intervalConstCorrectionMatrixEntrywise A Δt ηe W))]
  -- CORA's `E`, `F`, `G` at `η`, `E` from `e^{|A|Δt}` by scaling and squaring
  let cora : List (String × Json) :=
    match d.sys.taylorMatricesFloat Δt η with
    | none => [("WCora", Json.null), ("FCora", Json.null), ("GCora", Json.null)]
    | some T => [("WCora", printMat dops.showExact T.W),
        ("FCora", printIntervalMat dops.showExact T.F),
        ("GCora", printIntervalMat dops.showExact T.G)]
  -- the norm-based `F` of `intervalCorrectionMatrix` and the entrywise matrices
  pure ([("eAdt", printIntervalMat dops.showExact (d.sys.expIntervalFloat Δt Δt η)),
    ("F", printIntervalMat dops.showExact
      (MatExp.intervalCorrectionMatrix (Interval.point d.sys.A) Δt η))] ++ entrywise ++ cora)

/-- `linearSys.verifyCorrection`: the balancing scales of `A` and the matrices `F` and `G` of
`priv_verifyRA_supportFunc`'s `aux_intmat` at `Δt`, with the orders their sums stopped at; `null`
for a matrix whose sum does not stop by order `74` or whose remainder is not admissible. -/
def handleLinearSysVerifyCorrection (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "verifyCorrection" req ["A", "B", "c", "C", "D", "k", "E", "F", "timeStep"]
  let d ← parseLinearSys dops req
  let Δt ← aux_timeStep dops req
  let s := (MatExp.balanceScalesFloat d.sys.A).sup
  let out := fun (name : String) (r : Option (ℕ × Interval (Mat 𝕋 d.n d.n))) =>
    match r with
    | none => [(name ++ "Order", Json.null), (name, Json.null)]
    | some (η, M) => [(name ++ "Order", Lean.toJson η), (name, printIntervalMat dops.showExact M)]
  pure ([("scales", printVec dops.showExact s)]
    ++ out "F" (MatExp.verifyCorrectionStateFloat d.sys.A s Δt)
    ++ out "G" (MatExp.verifyCorrectionInputFloat d.sys.A s Δt))

/-- `linearSys.expBall`: `MatExp.expBallFloat` of `A` at `Δt` with the balancing scales of `A`,
the matrix `D` and the balanced radius `r` with `‖S⁻¹(e^{AΔt} − D)S‖ ≤ r`; `null` for none. -/
def handleLinearSysExpBall (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "expBall" req ["A", "timeStep"]
  let dA ← parseMatDyn dops.readExact (← field req "A")
  if hA : dA.r = dA.c then
    let A : Mat 𝕋 dA.r dA.r := cast (congrArg (Mat 𝕋 dA.r) hA.symm) dA.M
    let Δt ← aux_timeStep dops req
    match MatExp.expBallFloat A ((MatExp.balanceScalesFloat A).sup) Δt with
    | none => pure [("D", Json.null), ("r", Json.null)]
    | some (D, r) => pure [("D", printMat dops.showExact D), ("r", Json.str (dops.showExact r))]
  else throw s!"`A` must be square, not {dA.r}×{dA.c}"

/-- `linearSys.energyGrowth`: `MatExp.energyWeightFloat` of `A` at the rate `1/t_f` (`P`, `null`
if `A` has not the form) and `MatExp.energyGrowthFloat`'s factor `kappa` with the balancing scales
of `A` (`null` if the weight is not accepted). -/
def handleLinearSysEnergyGrowth (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "energyGrowth" req ["A", "tFinal"]
  let dA ← parseMatDyn dops.readExact (← field req "A")
  if hA : dA.r = dA.c then
    let A : Mat 𝕋 dA.r dA.r := cast (congrArg (Mat 𝕋 dA.r) hA.symm) dA.M
    let ρ := FloatOps.divUp FloatOps.one (← aux_scalar dops req "tFinal")
    let P := match MatExp.energyWeightFloat A ρ with
      | none => Json.null
      | some P => printMat dops.showExact P.2
    let κ := match MatExp.energyGrowthFloat A ((MatExp.balanceScalesFloat A).sup) ρ with
      | none => Json.null
      | some κ => Json.str (dops.showExact κ)
    pure [("P", P), ("kappa", κ)]
  else throw s!"`A` must be square, not {dA.r}×{dA.c}"

/-- The optional input of a zonotope request: `B`, and the center `uc` and generators `GU` of its
set. -/
def parseVerifyZonoInput (dops : DtypeOps 𝕋) (n : Nat) (req : Json) :
    Except String (Σ q : Nat, Mat 𝕋 n q × Vec 𝕋 q × (Σ k : Nat, Mat 𝕋 q k)) := do
  match fieldOpt req "B" with
  | none => pure ⟨0, fun _ j => j.elim0, fun j => j.elim0, ⟨0, fun j => j.elim0⟩⟩
  | some jB => do
    let B ← parseMatRowsFixed dops.readExact n jB
    let uc ← parseVecFixed dops.readExact B.1 (← field req "uc")
    let GU ← parseMatRowsFixed dops.readExact B.1 (← field req "GU")
    pure ⟨B.1, B.2, uc, GU⟩

/-- The candidates of a growth bound, field `growth`: a list of `{"rate", "P"}`, the weight `P`
optional; none without the field. -/
private def aux_growthCandidates (dops : DtypeOps 𝕋) (n : Nat) (req : Json) :
    Except String (List (𝕋 × Option (Mat 𝕋 n n))) := do
  match fieldOpt req "growth" with
  | none => pure []
  | some _ =>
    (← arrField req "growth").toList.mapM fun j => do
      let ρ ← aux_scalar dops j "rate"
      let P ← match fieldOpt j "P" with
        | none => pure none
        | some jP => do
          let ⟨r, P⟩ ← parseMatColsFixed dops.readExact n jP
          if h : r = n then pure (some fun i k => P (Fin.cast h.symm i) k)
          else throw s!"growth: `P` must be {n}×{n}, not {r}×{n}"
      pure (ρ, P)

/-- A pass of `verifySupportFunc` as the reply's `trace` lists it: step size, steps asked for and
outcome, and where the pass could run its constants and one matrix per quantity, a row per time. -/
private def aux_verifyPass (dops : DtypeOps 𝕋) {r n : Nat}
    (P : LinearSys.VerifySupportPassTrace 𝕋 r n) : Json :=
  let x := fun a : 𝕋 => Json.str (dops.showExact a)
  let outcome := match P.outcome with
    | .notConverged => "notConverged"
    | .noBound => "noBound"
    | .falsified _ _ => "falsified"
    | .decided _ => "decided"
  let head := [("timeStep", x P.timeStep), ("nrSteps", Lean.toJson P.nrSteps),
    ("outcome", Json.str outcome)]
  match P.data with
  | none => Json.mkObj head
  | some D =>
    let S := D.steps.toArray
    let col := fun f : LinearSys.VerifySupportStepData 𝕋 r n → Vec 𝕋 r =>
      printMat dops.showExact fun (k : Fin S.size) q => f S[k] q
    -- the value at `t_0` first, then the value after each step
    let times := fun (a₀ : Vec 𝕋 r) (f : LinearSys.VerifySupportStepData 𝕋 r n → Vec 𝕋 r) =>
      let R : Array (Vec 𝕋 r) := #[a₀] ++ S.map f
      printMat dops.showExact fun (k : Fin R.size) q => R[k] q
    Json.mkObj (head ++ [("rD", x D.rD), ("Y", x D.Y), ("f", x D.f), ("betaF", x D.βF),
      ("betaW", x D.βw), ("betaG", x D.βg), ("betaU", x D.βU),
      ("E", times D.err₀ (·.errNext)), ("curv", col (·.curv)), ("inputG", col (·.inputG)),
      ("cw", col (·.cw)), ("cwd", col (·.cwd)), ("cov", col (·.cov)), ("cin", col (·.cin)),
      ("up", times D.up₀ (·.up)), ("low", col (·.low)),
      ("flag", Json.arr (S.map fun t => Json.arr (Array.ofFn fun q => Json.bool (t.flag q))))])

/-- The optional flag `values` of the zonotope verification, `false` if absent. -/
private def aux_values (req : Json) : Except String Bool :=
  match fieldOpt req "values" with
  | none => pure false
  | some j => match j.getBool? with
    | .ok b => pure b
    | .error _ => throw "`values` must be a boolean"

/-- The optional `window`: per row `null`, the whole horizon, or `{lo, hi}`, `hi` the horizon when
absent; the ends exactly. -/
private def aux_windows (dops : DtypeOps 𝕋) (r : Nat) (tFinal : 𝕋) (req : Json) :
    Except String (Fin r → ℚ × ℚ) := do
  let T : ℚ := ToRat.toRat tFinal
  let some j := fieldOpt req "window" | pure fun _ => (0, T)
  let js ← match j.getArr? with
    | .ok a => pure a
    | .error _ => throw "verifySupportFunc: `window` must be an array, one entry per row"
  if js.size ≠ r then throw s!"verifySupportFunc: `window` needs {r} entries, one per row"
  let ws ← js.mapM fun w => do
    if w == Json.null then return (0, T)
    checkFields "verifySupportFunc" w ["lo", "hi"]
    let lo : ℚ := ToRat.toRat (← aux_scalar dops w "lo")
    let hi : ℚ ← match fieldOpt w "hi" with
      | none => pure T
      | some _ => pure (ToRat.toRat (← aux_scalar dops w "hi"))
    pure (lo, hi)
  pure fun q => ws.getD q.val (0, T)

/-- A witness of the violation of row `ab` at the time `k Δt`: `b` and `beta` the signs that push
the row's value up, with the points `x0`, `u`, and `proven` whether
`LinearSys.verifyZonotopeWitnessFloat` shows the violation there. -/
private def aux_witness (dops : DtypeOps 𝕋) {n m k p o : Nat} (A : Mat 𝕋 n n) (c : Vec 𝕋 n)
    (G : Mat 𝕋 n m) (Bm : Mat 𝕋 n k) (uc : Vec 𝕋 k) (GU : Mat 𝕋 k p) (C : Mat 𝕋 o n)
    (ab : Vec 𝕋 o × 𝕋) (Δt : 𝕋) (steps : ℕ) : Json :=
  let t : 𝕋 := nsmulUp steps Δt
  let dot {l : Nat} (u v : Vec 𝕋 l) : 𝕋 :=
    (List.finRange l).foldl (fun acc i => FloatOps.addUp acc (FloatOps.mulUp (u i) (v i)))
      FloatOps.zero
  -- the row along the states at `t`, about: `a' C e^{tA}`
  let ℓ : Vec 𝕋 n := fun i => dot ab.1 fun h => C h i
  let s := (MatExp.balanceScalesFloat A).sup
  let w : Vec 𝕋 n := match MatExp.expBallFloat A s t with
    | some (D, _) => fun j => dot ℓ fun i => D i j
    | none => ℓ
  let sign (v : 𝕋) : 𝕋 :=
    if FloatOps.le FloatOps.zero v then FloatOps.one else FloatOps.neg FloatOps.one
  let b : Vec 𝕋 m := fun j => sign (dot w fun i => G i j)
  let β : Vec 𝕋 p := fun j => sign (dot w fun i => dot (Bm i) fun h => GU h j)
  -- the proof, at the exact time only
  let proven := decide ((ToRat.toRat t : ℚ) = steps * ToRat.toRat Δt) &&
    LinearSys.verifyZonotopeWitnessFloat A c G Bm uc GU C ⟨true, [ab]⟩ t b β
  Json.mkObj [("b", printVec dops.showExact b), ("beta", printVec dops.showExact β),
    ("x0", printVec dops.showExact fun i => FloatOps.addUp (c i) (dot (G i) b)),
    ("u", printVec dops.showExact fun i => FloatOps.addUp (uc i) (dot (GU i) β)),
    ("proven", Json.bool proven)]

/-- `linearSys.verifySupportFunc`: `LinearSys.verifySupportReducedFloat` of `ẋ = Ax + Bu`,
`u ∈ ⟨uc, GU⟩`, from `⟨x0, G0⟩` against `(Cs C x)_q ≤ d_q`; with `trace` every pass. -/
def handleLinearSysVerifySupportFunc (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "verifySupportFunc" req
    ["A", "x0", "G0", "B", "uc", "GU", "Cs", "C", "d", "tFinal", "minStep", "fuel", "growth",
      "steps", "shrink", "trace", "window", "values"]
  let dA ← parseMatDyn dops.readExact (← field req "A")
  if hA : dA.r = dA.c then
    let n := dA.r
    let A : Mat 𝕋 n n := cast (congrArg (Mat 𝕋 dA.r) hA.symm) dA.M
    -- the initial set, the input, the output matrix, the rows and their offsets
    let x0 ← parseVecFixed dops.readExact n (← field req "x0")
    let G0 ← parseMatRowsFixed dops.readExact n (← field req "G0")
    let inp ← parseVerifyZonoInput dops n req
    let C ← parseMatColsFixed dops.readExact n (← field req "C")
    let Cs ← parseMatColsFixed dops.readExact C.1 (← field req "Cs")
    let d ← parseVecFixed dops.readExact Cs.1 (← field req "d")
    -- the first pass's steps and the factor of the step size
    let steps ← match fieldOpt req "steps" with
      | none => pure 128
      | some _ => natField req "steps"
    let shrink ← match fieldOpt req "shrink" with
      | none => pure (FloatOps.half (FloatOps.half FloatOps.one))
      | some _ => aux_scalar dops req "shrink"
    if steps = 0 || !(FloatOps.ltStrict FloatOps.zero shrink &&
        FloatOps.ltStrict shrink FloatOps.one) then
      throw "verifySupportFunc: `steps` must be positive and `shrink` in (0, 1)"
    let tFinal ← aux_scalar dops req "tFinal"
    let window ← aux_windows dops Cs.1 tFinal req
    let res := LinearSys.verifySupportReducedFloat A x0 G0.2 inp.2.1 inp.2.2.1 inp.2.2.2.2 Cs.2
      C.2 d tFinal (← aux_scalar dops req "minStep")
      (← natField req "fuel") (← aux_growthCandidates dops n req) steps shrink window
    -- the falsifying time as a count of the last step size
    let fals := match res.falsification with
      | none => [("falsStep", Json.null), ("falsSpec", Json.null)]
      | some (t, q) => [("falsStep", Lean.toJson (t / ToRat.toRat res.timeStep).num),
          ("falsSpec", Lean.toJson q.val)]
    -- the growth bound and, for a violation, its witness
    let values ← if !(← aux_values req) then pure [] else
      let witness := match res.falsification with
        | none => Json.null
        | some (t, q) => aux_witness dops A x0 G0.2 inp.2.1 inp.2.2.1 inp.2.2.2.2 C.2
            (Cs.2 q, d q) res.timeStep (t / ToRat.toRat res.timeStep).num.toNat
      pure [("kappa", Json.str (dops.showExact res.kappa)),
        ("mu", Json.str (dops.showExact res.mu)), ("witness", witness)]
    pure ([("verified", Lean.toJson (res.verdict == some true)),
      ("falsified", Lean.toJson (res.verdict == some false)),
      ("iterations", Lean.toJson res.iterations),
      ("timeStep", Json.str (dops.showExact res.timeStep)), ("nrSteps", Lean.toJson res.nrSteps)]
      ++ fals ++ values ++ (← match fieldOpt req "trace" with
        | some (Json.bool true) =>
          pure [("trace", Json.arr (res.passes.toArray.map fun p => aux_verifyPass dops (p ())))]
        | none | some (Json.bool false) => pure []
        | _ => throw "verifySupportFunc: `trace` must be a boolean"))
  else throw s!"`A` must be square, not {dA.r}×{dA.c}"

/-- The specifications of the zonotope verification: safe or unsafe, rows `a` with offsets `b`. -/
def parseVerifySpecs (dops : DtypeOps 𝕋) (q : Nat) (j : Json) :
    Except String (List (LinearSys.VerifySpecSet 𝕋 q)) := do
  let jspecs ← match j.getArr? with
    | .ok a => pure a
    | .error _ => throw "`specs` must be an array"
  jspecs.toList.mapM fun js => do
    let safe ← match (← field js "safe").getBool? with
      | .ok b => pure b
      | .error _ => throw "`safe` must be a boolean"
    let H ← parseMatColsFixed dops.readExact q (← field js "A")
    let b ← parseVecFixed dops.readExact H.1 (← field js "b")
    pure { safe := safe, rows := (List.finRange H.1).map fun i => (H.2 i, b i) }

/-- A grid of CORA's tuning: `{timeStep, full, budget}` per step. -/
private def aux_verifyGrid (dops : DtypeOps 𝕋) (j : Json) :
    Except String (List (LinearSys.VerifyGridStep 𝕋)) := do
  let jgrid ← match j.getArr? with
    | .ok a => pure a
    | .error _ => throw "`grid` must be an array"
  jgrid.toList.mapM fun jg => do
    let full ← match (← field jg "full").getBool? with
      | .ok b => pure b
      | .error _ => throw "`full` must be a boolean"
    let Δt ← aux_scalar dops jg "timeStep"
    let budget ← aux_scalar dops jg "budget"
    pure { Δt := Δt, full := full, budget := budget }

/-- The optional field `growth` of a Lyapunov certificate, `0` (a stable matrix) if absent. -/
private def aux_growth (dops : DtypeOps 𝕋) (req : Json) : Except String 𝕋 :=
  match fieldOpt req "growth" with
  | none => pure Float.FloatOps.zero
  | some _ => aux_scalar dops req "growth"

/-- The optional Lyapunov certificate `P`, `L` (both n×n), `a` and `growth` of a request. -/
def parseLyapunovCert (dops : DtypeOps 𝕋) (n : Nat) (req : Json) :
    Except String (Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)) := do
  let square := fun (name : String) => do
    let ⟨r, M⟩ ← parseMatColsFixed dops.readExact n (← field req name)
    if h : r = n then pure (h ▸ M : Mat 𝕋 n n) else throw s!"`{name}` must be {n}×{n}"
  match fieldOpt req "P" with
  | none => pure none
  | some _ => pure (some (← square "P", ← square "L", ← aux_scalar dops req "a",
    ← aux_growth dops req))

/-- Whether a request bounds the curvature of its steps from the speed `A x + u`: `curvature` is
`"speed"`, or `"matrix"`, which is meant when absent. -/
def parseCurvatureSpeed (req : Json) : Except String Bool :=
  match fieldOpt req "curvature" with
  | none => pure false
  | some j => match j.getStr? with
    | .ok "matrix" => pure false
    | .ok "speed" => pure true
    | _ => throw "`curvature` must be \"matrix\" or \"speed\""

/-- A set of the zonotope verification: the center, the generators and the radius of its box. -/
private def aux_showVerifyZono (dops : DtypeOps 𝕋) {q : Nat} (Y : LinearSys.VerifyZono 𝕋 q) :
    Json :=
  Json.mkObj [("c", printVec dops.showExact Y.c),
    ("G", Json.arr (Y.G.map (printVec dops.showExact)).toArray),
    ("r", printVec dops.showExact Y.r)]

/-- Per specification and row `a` the support `LinearSys.verifyZonoSupportUpFloat` of a set. -/
private def aux_supports (dops : DtypeOps 𝕋) {q : Nat} (specs : List (LinearSys.VerifySpecSet 𝕋 q))
    (Y : LinearSys.VerifyZono 𝕋 q) : Json :=
  Json.arr (specs.map fun S => Json.arr (S.rows.map fun ab => Json.str (dops.showExact
    (LinearSys.verifyZonoSupportUpFloat Y ab.1 fun _ => FloatOps.zero))).toArray).toArray

/-- A column box as `{lo, hi}`. -/
private def aux_showColBox (dops : DtypeOps 𝕋) {r : Nat} (I : Interval (Mat 𝕋 r 1)) : Json :=
  Json.mkObj [("lo", printVec dops.showExact fun i : Fin r => I.inf i 0),
    ("hi", printVec dops.showExact fun i : Fin r => I.sup i 0)]

/-- `linearSys.verifyZonotopePass`: `LinearSys.verifyZonotopePassFloat` on the grid; per step `null`
or the output set and flags, with `values` the supports; `steps` `null` with no enclosure. -/
def handleLinearSysVerifyZonotopePass (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "verifyZonotopePass" req
    ["A", "x0", "G0", "B", "uc", "GU", "C", "specs", "grid", "P", "L", "a", "growth",
      "curvature", "values"]
  let dA ← parseMatDyn dops.readExact (← field req "A")
  if hA : dA.r = dA.c then
    let n := dA.r
    let A : Mat 𝕋 n n := cast (congrArg (Mat 𝕋 dA.r) hA.symm) dA.M
    let x0 ← parseVecFixed dops.readExact n (← field req "x0")
    let G0 ← parseMatRowsFixed dops.readExact n (← field req "G0")
    let inp ← parseVerifyZonoInput dops n req
    let C ← parseMatColsFixed dops.readExact n (← field req "C")
    let q := C.1
    let values ← aux_values req
    -- the certificate, the specifications and the grid
    let cert ← parseLyapunovCert dops n req
    let specs ← parseVerifySpecs dops q (← field req "specs")
    let grid ← aux_verifyGrid dops (← field req "grid")
    -- the pass, then per step its output set and flags
    let res := LinearSys.verifyZonotopePassFloat A x0 G0.2 inp.2.1 inp.2.2.1 inp.2.2.2.2 C.2
      specs cert (← parseCurvatureSpeed req) grid
    match res with
    | none => pure [("steps", Json.null)]
    | some outs => pure [("steps", Json.arr (outs.map fun o => match o with
        | none => Json.null
        | some (Y, fl) => Json.mkObj ([("set", aux_showVerifyZono dops Y),
            ("flags", Json.arr (fl.map Lean.toJson).toArray)]
            ++ if values then [("support", aux_supports dops specs Y)] else [])).toArray)]
  else throw s!"`A` must be square, not {dA.r}×{dA.c}"

-- the reply's `witnesses` are the boxes that a step of the witness check computes
set_option linter.stepOf false
/-- `linearSys.verifyZonotopeRun`: `LinearSys.verifyZonotopeRunFloat` on passes and witnesses;
`verdict` `true`, `false` or `null`, with `values` also the witnesses' boxes (README). -/
def handleLinearSysVerifyZonotopeRun (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "verifyZonotopeRun" req
    ["A", "x0", "G0", "B", "uc", "GU", "C", "specs", "passes", "witnesses", "tFinal", "P", "L", "a",
      "growth", "curvature", "values"]
  let dA ← parseMatDyn dops.readExact (← field req "A")
  if hA : dA.r = dA.c then
    let n := dA.r
    let A : Mat 𝕋 n n := cast (congrArg (Mat 𝕋 dA.r) hA.symm) dA.M
    let x0 ← parseVecFixed dops.readExact n (← field req "x0")
    let G0 ← parseMatRowsFixed dops.readExact n (← field req "G0")
    let inp ← parseVerifyZonoInput dops n req
    let C ← parseMatColsFixed dops.readExact n (← field req "C")
    let q := C.1
    let cert ← parseLyapunovCert dops n req
    -- the specifications and the passes' grids
    let specs ← parseVerifySpecs dops q (← field req "specs")
    let jpasses ← match (← field req "passes").getArr? with
      | .ok a => pure a
      | .error _ => throw "`passes` must be an array"
    let passes ← jpasses.toList.mapM (aux_verifyGrid dops)
    -- the witnesses: a specification's index, a time and the coefficients `b`, `β`
    let jwit ← match (← field req "witnesses").getArr? with
      | .ok a => pure a
      | .error _ => throw "`witnesses` must be an array"
    let witnesses ← jwit.toList.mapM fun jw => do
      let i ← natField jw "spec"
      let tw ← aux_scalar dops jw "t"
      let b ← parseVecFixed dops.readExact G0.1 (← field jw "b")
      let β ← parseVecFixed dops.readExact inp.2.2.2.1 (← field jw "beta")
      pure (i, tw, b, β)
    let res := LinearSys.verifyZonotopeRunFloat A x0 G0.2 inp.2.1 inp.2.2.1 inp.2.2.2.2 C.2
      specs cert (← parseCurvatureSpeed req) passes witnesses (← aux_scalar dops req "tFinal")
    let verdict := [("verdict", match res with
      | some v => Lean.toJson v
      | none => Json.null)]
    if !(← aux_values req) then return verdict
    -- the boxes the witness check computes
    let boxes := witnesses.map fun w =>
      match LinearSys.step_verifyWitnessBoxesFloat A x0 G0.2 inp.2.1 inp.2.2.1 inp.2.2.2.2 C.2
          w.2.1 w.2.2.1 w.2.2.2 with
      | some (X₀, u, Y) => Json.mkObj [("x0", aux_showColBox dops X₀),
          ("u0", aux_showColBox dops u), ("y", aux_showColBox dops Y)]
      | none => Json.null
    pure (verdict ++ [("witnesses", Json.arr boxes.toArray)])
  else throw s!"`A` must be square, not {dA.r}×{dA.c}"

set_option linter.stepOf true

/-- The skipped stretches of cells `[[a, b], …]` of the adaptive reach, none if absent. -/
private def aux_adaptiveSkip (req : Json) : Except String (List (ℕ × ℕ)) := do
  match fieldOpt req "skip" with
  | none => pure []
  | some j => match j.getArr? with
    | .ok a => a.toList.mapM fun p => match p.getArr? with
      | .ok #[a, b] => match a.getNat?, b.getNat? with
        | .ok a, .ok b => pure (a, b)
        | _, _ => throw "a stretch of `skip` must be two naturals"
      | _ => throw "a stretch of `skip` must be `[from, to]`"
    | .error _ => throw "`skip` must be an array"

/-- `linearSys.reachAdaptiveSound`: `LinearSys.reachAdaptiveSoundFloat`, served at every dtype since
`LinearSys.reachAdaptiveSoundFloat_outer` proves it an enclosure at every sound one. -/
@[noinline, nospecialize]
def handleLinearSysReachAdaptiveSound (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reachAdaptiveSound" req
    ["A", "x0", "G0", "B", "uc", "GU", "C", "P", "L", "a", "growth", "tFinal", "error", "levels",
      "skip", "maxTrials", "curvature"]
  let dA ← parseMatDyn dops.readExact (← field req "A")
  if hA : dA.r = dA.c then
    let n := dA.r
    let A : Mat 𝕋 n n := cast (congrArg (Mat 𝕋 dA.r) hA.symm) dA.M
    -- the sets, the output matrix and the certificate
    let x0 ← parseVecFixed dops.readExact n (← field req "x0")
    let ⟨_, G0⟩ ← parseMatRowsFixed dops.readExact n (← field req "G0")
    let ⟨_, Bm, uc, ⟨_, GU⟩⟩ ← parseVerifyZonoInput dops n req
    let ⟨_, C⟩ ← match fieldOpt req "C" with
      | none => pure ⟨n, aux_eye n⟩
      | some j => parseMatColsFixed dops.readExact n j
    let cert ← parseLyapunovCert dops n req
    -- the horizon, the error bound and the grid
    let T ← aux_scalar dops req "tFinal"
    let emax ← aux_scalar dops req "error"
    let N ← natField req "levels"
    let skip ← aux_adaptiveSkip req
    let fuel ← natField req "maxTrials"
    let speed ← parseCurvatureSpeed req
    match LinearSys.reachAdaptiveSoundFloat A x0 G0 Bm uc GU C cert speed T emax N skip fuel with
    | none => throw "reachAdaptiveSound: a step of the finest level exceeds `error` or has no \
        enclosure, or `maxTrials` ran out"
    | some steps => pure [("steps", Json.arr (steps.map fun r => Json.mkObj
        [("start", Lean.toJson r.start), ("width", Lean.toJson r.width),
         ("timeStep", Json.str (dops.showExact r.Δt)),
         ("budget", Json.str (dops.showExact r.budget)),
         ("error", Json.str (dops.showExact r.error)),
         ("errorEnd", Json.str (dops.showExact r.errorEnd)),
         ("timeInterval", (r.sets.map fun S => aux_showVerifyZono dops S.1).getD Json.null),
         ("timePoint", (r.sets.map fun S => aux_showVerifyZono dops S.2).getD Json.null)]).toArray)]
  else throw s!"`A` must be square, got {dA.r}×{dA.c}"

/-- `linearSys.reachStandardSound`: `LinearSys.reachStandardSoundFloat`, served at every dtype since
`LinearSys.reachStandardSoundFloat_outer` proves it an enclosure at every sound one. -/
@[noinline, nospecialize]
def handleLinearSysReachStandardSound (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reachStandardSound" req
    ["A", "x0", "G0", "B", "uc", "GU", "C", "P", "L", "a", "growth", "timeStep", "steps",
      "zonotopeOrder", "curvature"]
  let dA ← parseMatDyn dops.readExact (← field req "A")
  if hA : dA.r = dA.c then
    let n := dA.r
    let A : Mat 𝕋 n n := cast (congrArg (Mat 𝕋 dA.r) hA.symm) dA.M
    -- the sets, the output matrix and the certificate
    let x0 ← parseVecFixed dops.readExact n (← field req "x0")
    let ⟨_, G0⟩ ← parseMatRowsFixed dops.readExact n (← field req "G0")
    let ⟨_, Bm, uc, ⟨_, GU⟩⟩ ← parseVerifyZonoInput dops n req
    let ⟨_, C⟩ ← match fieldOpt req "C" with
      | none => pure ⟨n, aux_eye n⟩
      | some j => parseMatColsFixed dops.readExact n j
    let cert ← parseLyapunovCert dops n req
    -- the grid and the order
    let Δt ← aux_scalar dops req "timeStep"
    let N ← natField req "steps"
    let ρ ← natField req "zonotopeOrder"
    let speed ← parseCurvatureSpeed req
    match LinearSys.reachStandardSoundFloat A x0 G0 Bm uc GU C cert speed Δt ρ N with
    | none => throw "reachStandardSound: `timeStep` is not positive or a step has no enclosure"
    | some sets => pure [("steps", Json.arr (sets.map fun S => Json.mkObj
        [("timeInterval", aux_showVerifyZono dops S.1),
         ("timePoint", aux_showVerifyZono dops S.2)]).toArray)]
  else throw s!"`A` must be square, got {dA.r}×{dA.c}"

/-- `linearSys.reachStandardPolySound`: `LinearSys.reachStandardPolySoundFloat`, from the polynomial
zonotope `X0` (without an error box), the identifiers of its factors kept. -/
@[noinline, nospecialize]
def handleLinearSysReachStandardPolySound (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reachStandardPolySound" req
    ["A", "X0", "B", "uc", "GU", "C", "P", "L", "a", "growth", "timeStep", "steps",
      "zonotopeOrder", "curvature"]
  let dA ← parseMatDyn dops.readExact (← field req "A")
  if hA : dA.r = dA.c then
    let n := dA.r
    let A : Mat 𝕋 n n := cast (congrArg (Mat 𝕋 dA.r) hA.symm) dA.M
    -- the sets, the output matrix and the certificate
    let jX ← field req "X0"
    if (fieldOpt jX "E").isSome then throw "reachStandardPolySound: `X0` has an error box"
    let X ← parsePolyZonotopeFixed dops.readExact n jX
    let ids ← parsePolyZonotopeIds X jX
    let ⟨_, Bm, uc, ⟨_, GU⟩⟩ ← parseVerifyZonoInput dops n req
    let ⟨_, C⟩ ← match fieldOpt req "C" with
      | none => pure ⟨n, aux_eye n⟩
      | some j => parseMatColsFixed dops.readExact n j
    let cert ← parseLyapunovCert dops n req
    -- the grid, the order, then the sets over the factors of `X0`
    match LinearSys.reachStandardPolySoundFloat A X.c (fun i l => X.G l i) X.E (fun i l => X.GI l i)
        Bm uc GU C cert (← parseCurvatureSpeed req) (← aux_scalar dops req "timeStep")
        (← natField req "zonotopeOrder") (← natField req "steps") with
    | none => throw "reachStandardPolySound: `timeStep` is not positive or a step has no enclosure"
    | some sets => pure [("steps", Json.arr (sets.map fun S => Json.mkObj
        [("timeInterval", printPolyZonotopeIds dops.showExact S.1 ids),
         ("timePoint", printPolyZonotopeIds dops.showExact S.2 ids)]).toArray)]
  else throw s!"`A` must be square, got {dA.r}×{dA.c}"

/-- `linearSys.verifyKrylovPass`: `LinearSys.verifyKrylovPassFloat` (input in the state space,
directions `{w, plan, limit, strict, group}`, optional certificate of `A'`); the verdict (`false`:
undecided), per direction its windows' `{order, nu, err}` and bounds. -/
def handleLinearSysVerifyKrylovPass (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "verifyKrylovPass" req
    ["A", "x0", "G0", "uc", "GU", "dirs", "groups", "timeStep", "halvings", "steps", "eps", "p",
      "q", "P", "L", "a", "growth"]
  let dA ← parseMatDyn dops.readExact (← field req "A")
  if hA : dA.r = dA.c then
    let n := dA.r
    let A : Mat 𝕋 n n := cast (congrArg (Mat 𝕋 dA.r) hA.symm) dA.M
    let x0 ← parseVecFixed dops.readExact n (← field req "x0")
    let G0 ← parseMatRowsFixed dops.readExact n (← field req "G0")
    -- the input, in the state space
    let inp : Vec 𝕋 n × (Σ k : Nat, Mat 𝕋 n k) ← match fieldOpt req "uc" with
      | none => pure (fun _ => FloatOps.zero, ⟨0, fun _ j => j.elim0⟩)
      | some ju => do
        let uc ← parseVecFixed dops.readExact n ju
        let GU ← parseMatRowsFixed dops.readExact n (← field req "GU")
        pure (uc, GU)
    -- the directions
    let jdirs ← match (← field req "dirs").getArr? with
      | .ok a => pure a
      | .error _ => throw "`dirs` must be an array"
    let dirs ← jdirs.toList.mapM fun jd => do
      let w ← parseVecFixed dops.readExact n (← field jd "w")
      let jplan ← match (← field jd "plan").getArr? with
        | .ok a => pure a
        | .error _ => throw "`plan` must be an array"
      let plan : List (ℕ × ℕ) ← jplan.toList.mapM fun jp => match jp.getArr? with
        | .ok #[jk, jm] => match jk.getNat?, jm.getNat? with
          | .ok k, .ok m => pure (k, m)
          | _, _ => throw "a `plan` entry must be two naturals"
        | _ => throw "a `plan` entry must be `[order, steps]`"
      let strict ← match (← field jd "strict").getBool? with
        | .ok b => pure b
        | .error _ => throw "`strict` must be a boolean"
      let limit ← aux_scalar dops jd "limit"
      let group ← natField jd "group"
      pure ({ w := w, plan := plan, limit := limit, strict := strict, group := group } :
        LinearSys.VerifyKrylovDirection 𝕋 n)
    -- the certificate of `A'`, if given: `P`, `L` (both n×n) and `a`
    let square := fun (name : String) => do
      let ⟨r, M⟩ ← parseMatColsFixed dops.readExact n (← field req name)
      if h : r = n then pure (h ▸ M : Mat 𝕋 n n) else throw s!"`{name}` must be {n}×{n}"
    let cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋) ← match fieldOpt req "P" with
      | none => pure none
      | some _ => pure (some (← square "P", ← square "L", ← aux_scalar dops req "a",
        ← aux_growth dops req))
    -- the options and the pass
    let p := match fieldOpt req "p" with | none => 20 | some j => (j.getNat?).toOption.getD 20
    let q := match fieldOpt req "q" with | none => 10 | some j => (j.getNat?).toOption.getD 10
    let εb ← aux_scalar dops req "eps"
    let Δt₀ ← aux_scalar dops req "timeStep"
    let h ← natField req "halvings"
    let N ← natField req "steps"
    let verified := LinearSys.verifyKrylovPassFloat p q εb A x0 G0.2 inp.1 inp.2.2 dirs cert
      (← natField req "groups") Δt₀ h N
    -- per direction its windows and bounds
    let per := dirs.map fun d =>
      match LinearSys.verifyKrylovWindowsFloat p q εb A d.w Δt₀ d.plan cert with
      | none => Json.mkObj [("windows", Json.null), ("bounds", Json.null)]
      | some wins =>
        let jw := Json.arr (wins.map fun W => Json.mkObj [("order", Lean.toJson W.k),
          ("nu", Json.str (dops.showExact W.ν)), ("err", Json.str (dops.showExact W.err))]).toArray
        match LinearSys.verifyKrylovBoundsFloat x0 G0.2 inp.1 inp.2.2 d.w wins (2 ^ h)
            (FloatOps.half^[h] Δt₀) N with
        | none => Json.mkObj [("windows", jw), ("bounds", Json.null)]
        | some B => Json.mkObj [("windows", jw),
            ("bounds", Json.arr (B.map fun b => Json.str (dops.showExact b)).toArray)]
    pure [("verified", Json.bool verified), ("dirs", Json.arr per.toArray)]
  else throw s!"`A` must be square, not {dA.r}×{dA.c}"

/-- The one-set ops: a step's sets, solutions of the input and error terms. -/
def handleLinearSysStepOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Resp := do
  let sysFields := ["A", "B", "c", "C", "D", "k", "E", "F"]
  let d ← parseLinearSys dops req
  let sys := d.sys
  let n := d.n
  match op with
  -- one block of the reachable set: the time-point and time-interval sets
  | "oneStep" =>
    checkFields op req (sysFields ++ ["X", "U", "u", "timeStep", "taylorTerms"])
    -- the center of `U` joins `u` first, else the set over the step would lose its start
    match sys.oneStepMoved (← aux_zono dops req "X" n) (← aux_zono dops req "U" n)
        (← parseVecFixed dops.readExact n (← field req "u")) (← aux_timeStep dops req)
        (← natField req "taylorTerms") with
    | none => throw "refused: `timeStep` must be positive, `taylorTerms` at least 2 and \
        admissible, and the error box of `U` must hold 0"
    | some s => pure [("timePoint", printZonotope dops.showExact s.Rtp),
        ("timeInterval", printZonotope dops.showExact s.Rti)]
  -- CORA's closed form of the step: `none` when the exponential cannot be enclosed
  | "oneStepClosedForm" =>
    checkFields op req (sysFields ++ ["X", "U", "u", "timeStep", "taylorTerms"])
    match sys.oneStepClosedFormMoved (← aux_zono dops req "X" n) (← aux_zono dops req "U" n)
        (← parseVecFixed dops.readExact n (← field req "u")) (← aux_timeStep dops req)
        (← natField req "taylorTerms") with
    | none => pure [("timePoint", Json.null), ("timeInterval", Json.null)]
    | some s => pure [("timePoint", printZonotope dops.showExact s.Rtp),
        ("timeInterval", printZonotope dops.showExact s.Rti)]
  -- the homogeneous solution at the end of the step, and the whole step
  | "homogeneousSolution" =>
    checkFields op req (sysFields ++ ["X", "timeStep", "taylorTerms"])
    pure [("Z", printZonotope dops.showExact (sys.timePointStepFloat (← aux_timeStep dops req)
      (← natField req "taylorTerms") (← aux_zono dops req "X" n)))]
  | "post" =>
    checkFields op req (sysFields ++ ["X", "timeStep", "taylorTerms"])
    let Δt ← aux_timeStep dops req
    let η ← natField req "taylorTerms"
    let X ← aux_zono dops req "X" n
    pure [("timePoint", printZonotope dops.showExact (sys.timePointStepFloat Δt η X)),
      ("timeInterval", printZonotope dops.showExact (sys.timeIntervalFloat Δt η X))]
  -- the first window of the wrapping-free scheme, carried to step `k`
  | "initReach" =>
    checkFields op req (sysFields ++ ["Rtau", "timeStep", "taylorTerms", "step"])
    match sys.reachStepkWrappingFreeFloat (← aux_timeStep dops req) (← natField req "taylorTerms")
        (← aux_zono dops req "Rtau" n) (← natField req "step") with
    | none => pure [("Z", Json.null)]
    | some Z => pure [("Z", printZonotope dops.showExact Z)]
  -- the input solution, constant or time-varying
  | _ =>
    if op = "errorSolution_adaptive" then
      checkFields op req (sysFields ++ ["Vdyn", "Vstat", "timeStep", "taylorTerms"])
      let Vstat ← match fieldOpt req "Vstat" with
        | none => pure none
        | some j => do pure (some (← parseZonotopeFixed dops.readExact n j))
      pure [("Z", printZonotope dops.showExact (sys.errorSolutionAdaptiveFloat
        (← aux_timeStep dops req) (← natField req "taylorTerms") (← aux_zono dops req "Vdyn" n)
        Vstat))]
    else
      checkFields op req (sysFields ++ ["V", "r", "taylorTerms"])
      pure [("Z", printZonotope dops.showExact (sys.inputSolutionFloat
        (← aux_scalar dops req "r") (← natField req "taylorTerms") (← aux_zono dops req "V" n)))]

/-- A `k × k` matrix. -/
private def aux_square (dops : DtypeOps 𝕋) (k : Nat) (j : Json) : Except String (Mat 𝕋 k k) := do
  let ⟨r, M⟩ ← parseMatColsFixed dops.readExact k j
  if h : r = k then pure (h ▸ M) else throw s!"a square matrix of order {k} has {r} rows"

/-- `V` (`n` rows) and `H` of a subspace, its order read off `H`. -/
private def aux_basis (dops : DtypeOps 𝕋) (n : Nat) (j : Json) :
    Except String ((k : Nat) × Mat 𝕋 n k × Mat 𝕋 k k) := do
  let k ← natField (← field j "H") "rows"
  let H ← aux_square dops k (← field j "H")
  let ⟨r, V⟩ ← parseMatColsFixed dops.readExact k (← field j "V")
  if h : r = n then pure ⟨k, h ▸ V, H⟩ else throw s!"`V` has {r} rows, expected {n}"

/-- A window `{V, H, norm, F, error, steps}` of a vector of `n` states. -/
private def aux_window (dops : DtypeOps 𝕋) (n : Nat) (j : Json) :
    Except String (LinearSys.KrylovWindowIn 𝕋 n) := do
  let ⟨k, V, H⟩ ← aux_basis dops n j
  let ⟨m, F⟩ ← parseIntervalMatColsFixed dops.readExact k (← field j "F")
  if h : m = k then
    pure ⟨k, V, H, ← aux_scalar dops j "norm", h ▸ F, ← aux_scalar dops j "error",
      ← natField j "steps"⟩
  else throw s!"`F` has {m} rows, expected {k}"

/-- A subspace `{V, H, norm, bound}` of a vector of the input solution. -/
private def aux_space (dops : DtypeOps 𝕋) (n : Nat) (j : Json) :
    Except String (LinearSys.KrylovSpaceIn 𝕋 n) := do
  let ⟨k, V, H⟩ ← aux_basis dops n j
  pure ⟨k, V, H, ← aux_scalar dops j "norm", ← aux_scalar dops j "bound"⟩

/-- The constant input `{proj, H, V, G, bound, active}` of `n` states and `p` outputs. -/
private def aux_constant (dops : DtypeOps 𝕋) (n p : Nat) (j : Json) :
    Except String (LinearSys.KrylovConstantIn 𝕋 n p) := do
  let ⟨k, V, H⟩ ← aux_basis dops n j
  let ⟨m, G⟩ ← parseIntervalMatColsFixed dops.readExact k (← field j "G")
  let ⟨r, P⟩ ← parseMatColsFixed dops.readExact k (← field j "proj")
  let active ← match ← field j "active" with
    | Json.bool b => pure b
    | _ => throw "`active` is not a boolean"
  if h : m = k ∧ r = p then
    pure ⟨k, h.2 ▸ P, H, V, h.1 ▸ G, ← aux_scalar dops j "bound", active⟩
  else throw s!"`G` has {m} rows (expected {k}), `proj` {r} (expected {p})"

/-- The input split through `B` (`n × m`): `B ⟨0, G_U⟩` and `B c_U`, as `alg::Krylov` forms them
before the input solution and the constant input. -/
private def aux_inputSplit (dops : DtypeOps 𝕋) (n : Nat) (req : Json) : Resp := do
  let ⟨m, U⟩ ← parseZonotope dops.readExact (← field req "U")
  let ⟨r, B⟩ ← parseMatColsFixed dops.readExact m (← field req "B")
  if h : r = n then
    let B : Mat 𝕋 n m := h ▸ B
    let V : Zonotope (Vec 𝕋 n) :=
      ⟨U.h, mulVecUp B fun _ => FloatOps.zero, fun j => mulVecUp B (U.G j), U.I_error.mtimes B⟩
    let uTrans : Vec 𝕋 n := mulVecUp B U.c
    pure [("V", printZonotope dops.showExact V), ("uTrans", printVec dops.showExact uTrans)]
  else throw s!"`B` has {r} rows, expected {n}"

/-- `linearSys.reachKrylov`: `LinearSys.reachKrylovFloat`, the steps of CORA.cpp's Krylov reach
from what the other Krylov files computed, the exponentials `{M, E}` given (`expm`); with `U` and
`B`, also the input split through `B`. -/
def handleLinearSysReachKrylov (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  dops.requireUnguaranteed "linearSys.reachKrylov"
  checkFields "reachKrylov" req ["timeStep", "zonotopeOrder", "C", "R0", "RV", "vectors",
    "inputSpaces", "constant", "times", "expm", "U", "B"]
  let ⟨p, n, C⟩ ← parseMatDyn dops.readExact (← field req "C")
  -- what the steps take from the other Krylov files
  let vectors ← (← arrField req "vectors").toList.mapM fun j => match j with
    | Json.null => pure none
    | _ => do pure (some (← (← j.getArr?).toList.mapM (aux_window dops n)))
  let spaces ← (← arrField req "inputSpaces").toList.mapM fun j => match j with
    | Json.null => pure none
    | _ => do pure (some (← aux_space dops n j))
  let S : LinearSys.KrylovStepsIn 𝕋 n p := {
    C := C
    R0 := ← parseZonotopeFixed dops.readExact n (← field req "R0")
    RV := ← parseZonotopeFixed dops.readExact n (← field req "RV")
    vectors := vectors
    inputSpaces := spaces
    constant := ← aux_constant dops n p (← field req "constant")
    times := ← do
      let ⟨_, ts⟩ ← parseVecDyn dops.readExact (← field req "times")
      pure (List.ofFn ts) }
  -- the exponentials, found by the exact text of their matrix (as the oracle prints it)
  let key := fun (r c : Nat) (M : Mat 𝕋 r c) =>
    (r, c, (List.finRange r).flatMap fun i => (List.finRange c).map fun l => dops.showExact (M i l))
  let table ← (← arrField req "expm").toList.mapM fun j => do
    let M ← field j "M"
    let text ← (← arrField M "data").toList.mapM fun x => Lean.FromJson.fromJson? (α := String) x
    pure ((← natField M "rows", ← natField M "cols", text), ← field j "E")
  let expm : (k : Nat) → Mat 𝕋 k k → Option (Mat 𝕋 k k) := fun k M =>
    (table.lookup (key k k M)).bind fun E => (aux_square dops k E).toOption
  -- the steps, and the input split if asked
  let split ← match req.getObjVal? "U" with
    | .ok _ => aux_inputSplit dops n req
    | .error _ => pure []
  match LinearSys.reachKrylovFloat S (← aux_scalar dops req "timeStep")
      (← natField req "zonotopeOrder") expm with
  | none => throw "reachKrylov: an exponential is missing, or a zero vector has a subspace"
  | some out => pure ([("steps", Json.arr (out.toArray.map fun (tp, ti) => Json.mkObj
      [("timePoint", printZonotope dops.showExact tp),
       ("timeInterval", printZonotope dops.showExact ti)]))] ++ split)

/-- A plan of restart windows, `[[order, steps], …]`. -/
private def aux_plan (j : Json) : Except String (List (ℕ × ℕ)) := do
  let a ← match j.getArr? with
    | .ok a => pure a
    | .error _ => throw "a plan must be an array"
  a.toList.mapM fun jp => match jp.getArr? with
    | .ok #[jk, jm] => match jk.getNat?, jm.getNat? with
      | .ok k, .ok m => pure (k, m)
      | _, _ => throw "a plan entry must be two naturals"
    | _ => throw "a plan entry must be `[order, steps]`"

/-- `linearSys.reachKrylovSound`: `LinearSys.reachKrylovSoundFloat`, served at every dtype since
`LinearSys.reachKrylovSoundFloat_outer` proves it an enclosure at every sound one. -/
@[noinline, nospecialize]
def handleLinearSysReachKrylovSound (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reachKrylovSound" req
    ["A", "B", "C", "x0", "G0", "uc", "GU", "plans", "P", "L", "a", "growth", "eps", "p", "q",
      "timeStep", "steps", "zonotopeOrder"]
  let dA ← parseMatDyn dops.readExact (← field req "A")
  if hA : dA.r = dA.c then
    let n := dA.r
    let A : Mat 𝕋 n n := cast (congrArg (Mat 𝕋 dA.r) hA.symm) dA.M
    -- the output matrix, the initial set and the input set
    let ⟨_, C⟩ ← match fieldOpt req "C" with
      | none => pure ⟨n, aux_eye n⟩
      | some j => parseMatColsFixed dops.readExact n j
    let x0 ← parseVecFixed dops.readExact n (← field req "x0")
    let ⟨_, G⟩ ← parseMatRowsFixed dops.readExact n (← field req "G0")
    let ⟨m, B⟩ ← match fieldOpt req "B" with
      | none => pure ⟨0, fun _ l => l.elim0⟩
      | some j => parseMatRowsFixed dops.readExact n j
    let cU ← aux_vec dops req "uc" m
    -- the input set's generators, none if absent
    let ⟨_, GU⟩ ← match fieldOpt req "GU" with
      | none => pure ⟨0, fun _ k => k.elim0⟩
      | some j => parseMatRowsFixed dops.readExact m j
    -- the windows' plans and the certificate of `A`, if given
    let plans ← (← arrField req "plans").toList.mapM aux_plan
    let square := fun (name : String) => do
      let ⟨r, M⟩ ← parseMatColsFixed dops.readExact n (← field req name)
      if h : r = n then pure (h ▸ M : Mat 𝕋 n n) else throw s!"`{name}` must be {n}×{n}"
    let cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋) ← match fieldOpt req "P" with
      | none => pure none
      | some _ => pure (some (← square "P", ← square "L", ← aux_scalar dops req "a",
        ← aux_growth dops req))
    -- the options and the reach
    let p := match fieldOpt req "p" with | none => 20 | some j => (j.getNat?).toOption.getD 20
    let q := match fieldOpt req "q" with | none => 10 | some j => (j.getNat?).toOption.getD 10
    let εb ← aux_scalar dops req "eps"
    let Δt ← aux_timeStep dops req
    let N ← natField req "steps"
    let ρ ← natField req "zonotopeOrder"
    match LinearSys.reachKrylovSoundFloat p q εb A B C x0 G cU GU plans cert Δt N ρ with
    | none => throw "reachKrylovSound: a window could not be built or the plans end early, or \
        `timeStep` ≤ 0 or `q` = 0"
    | some out => pure [("steps", Json.arr (out.toArray.map fun (tp, ti) => Json.mkObj
        [("timePoint", printZonotope dops.showExact tp),
         ("timeInterval", printZonotope dops.showExact ti)]))]
  else throw s!"`A` must be square, got {dA.r}×{dA.c}"

end

/-- Every op of this file, without the `linearSys.` prefix. -/
def linearSysOpNames : List String :=
  [ "build", "reach", "canonicalForm", "isCanonicalForm", "outputSet", "taylorMatrices", "oneStep",
    "oneStepClosedForm", "verifyCorrection", "expBall", "energyGrowth", "verifySupportFunc",
    "verifyZonotopePass", "verifyZonotopeRun", "verifyKrylovPass", "linErrorBound", "reachAdaptive",
    "reachAdaptiveSound", "reachStandardSound",
    "reachStandardPolySound", "standardSteps", "wrappingFreeSteps",
    "blockStep", "reachInner",
    "homogeneousSolution", "post", "initReach", "errorSolution_adaptive", "affineSolution",
    "particularSolution_constant", "particularSolution_timeVarying", "reachKrylov",
    "reachKrylovSound", "initReachPost", "stepSolutions", "balanceScale", "scaledSystem",
    "suggestExpm", "simulateExact", "splitStateMatrix", "sampledDistance",
    "trajectoryError" ]

/-- `op` of `linearSys.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleLinearSysOp {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]
    (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "reach" => some (handleLinearSysReachOp dops req)
  -- the constructed system, then its canonical form
  | "build" => some (do
      let d ← parseLinearSys dops req
      let canonical ← handleLinearSysCanonicalForm dops req
      pure (("built", printLinearSys dops.showExact d.sys) :: canonical))
  | "canonicalForm" => some (handleLinearSysCanonicalForm dops req)
  | "isCanonicalForm" => some (do
      checkFields op req ["A", "B", "c", "C", "D", "k", "E", "F"]
      valueBool (LinearSys.isCanonicalFormFloat (← parseLinearSys dops req).sys))
  | "outputSet" => some (handleLinearSysOutputSet dops req)
  | "simulateExact" => some (handleLinearSysSimulateExact dops req)
  | "splitStateMatrix" => some (handleLinearSysSplitStateMatrix dops req)
  | "sampledDistance" => some (handleLinearSysSampledDistance dops req)
  | "trajectoryError" => some (handleLinearSysTrajectoryError dops req)
  | "taylorMatrices" => some (handleLinearSysTaylorMatrices dops req)
  -- the support-function verification and its matrices
  | "verifyCorrection" => some (handleLinearSysVerifyCorrection dops req)
  | "expBall" => some (handleLinearSysExpBall dops req)
  | "energyGrowth" => some (handleLinearSysEnergyGrowth dops req)
  | "verifySupportFunc" => some (handleLinearSysVerifySupportFunc dops req)
  | "verifyZonotopePass" => some (handleLinearSysVerifyZonotopePass dops req)
  | "verifyZonotopeRun" => some (handleLinearSysVerifyZonotopeRun dops req)
  | "verifyKrylovPass" => some (handleLinearSysVerifyKrylovPass dops req)
  | "linErrorBound" => some (handleLinErrorBound dops req)
  | "balanceScale" => some (handleBalanceScale dops req)
  | "scaledSystem" => some (handleScaledSystem dops req)
  | "suggestExpm" => some (handleSuggestExpm dops req)
  | "reachAdaptive" => some (handleReachAdaptive dops req)
  | "reachAdaptiveSound" => some (handleLinearSysReachAdaptiveSound dops req)
  | "reachStandardSound" => some (handleLinearSysReachStandardSound dops req)
  | "reachStandardPolySound" => some (handleLinearSysReachStandardPolySound dops req)
  -- the Krylov reaches: CORA.cpp's steps (`nearest`), the proved one (every dtype)
  | "reachKrylov" => some (handleLinearSysReachKrylov dops req)
  | "reachKrylovSound" => some (handleLinearSysReachKrylovSound dops req)
  | "standardSteps" => some (handleStandardSteps dops req)
  | "initReachPost" => some (handleInitReachPost dops req)
  | "stepSolutions" => some (handleStepSolutions dops req)
  | "wrappingFreeSteps" => some (handleWrappingFreeSteps dops req)
  | "blockStep" => some (handleBlockStep dops req)
  | "reachInner" => some (handleReachInner dops req)
  | "oneStep" | "oneStepClosedForm" | "homogeneousSolution" | "post" | "initReach"
  | "errorSolution_adaptive"
  | "affineSolution" | "particularSolution_constant" | "particularSolution_timeVarying" =>
    some (handleLinearSysStepOp dops op req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
