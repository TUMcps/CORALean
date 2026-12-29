import CORALean.ContDynamics.LinParamSys.Operations.InputSolutionZonoFloat
import CORALean.ContDynamics.Reach.Operations.Horizon
import CORALean.ContDynamics.LinParamSys.Operations.ReachFloat
import CORALean.ContDynamics.LinParamSys.Operations.ReachFloatInput
import CORALean.ContDynamics.LinParamSys.Operations.ReachZonoFloat
import CORALean.ContDynamics.LinParamSys.Operations.ReachZonoUnboundedFloat
import CORALean.ContDynamics.LinParamSys.Operations.ReachZonoVaryingFloat
import CORALean.Examples.Oracle.Ops.LinParamInputOps
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.Specification.Instances

/-!
# The linear-parametric-system ops: CORA's `linParamSys` reach

Thin adapters over `LinParamSys.reachFloat` and `.reachFloatInput`, the float definitions
`references/coverage/contDynamics/linParamSys.md` links; the wire shape is in
`experiments/oracle/README.md`. `A` stays an interval matrix and window `k` comes from the first
by `[e^{[A] t_k}]`, not from CORA's `post`; the Taylor order is raised until admissible.
`reachZono` is `LinParamSys.reachZonoFloat`: `A` a matrix zonotope of one generator, stepped as
CORA's `post`.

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

/-- `a` as an exact fraction. -/
private def aux_ratOf : ExactScalar → ℚ
  | .dy ⟨m, e⟩ => if e ≥ 0 then (m * 2 ^ e.toNat : ℤ) else (m : ℚ) / (2 ^ (-e).toNat : ℕ)
  | .decNeg m d => (m : ℚ) / (10 ^ d : ℕ)

/-- The interval matrix `d`, square. -/
private def aux_square (d : DynBoxMat 𝕋) (h : d.r = d.c) : Interval (Mat 𝕋 d.r d.r) :=
  match d, h with
  | ⟨_, _, I⟩, rfl => I

/-- The interval matrix `d` read with `n` rows. -/
private def aux_rows (d : DynBoxMat 𝕋) (n : Nat) (h : d.r = n) : Interval (Mat 𝕋 n d.c) :=
  match d, n, h with
  | ⟨_, _, I⟩, _, rfl => I

/-- A zonotope list as the response array. -/
private def aux_zs (dops : DtypeOps 𝕋) {n : Nat} (l : List (Zonotope (Vec 𝕋 n))) : Json :=
  Json.arr (l.toArray.map (printZonotope dops.showExact))

/-- An interval matrix field: `{"inf","sup"}`, or a plain matrix as the point interval. -/
private def aux_intervalMat (dops : DtypeOps 𝕋) (j : Json) : Except String (DynBoxMat 𝕋) :=
  match fieldOpt j "inf" with
  | some _ => parseBoxMat dops.readExact j
  | none => do
    let d ← parseMatDyn dops.readExact j
    pure ⟨d.r, d.c, ⟨d.M, d.M⟩⟩


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `linParamSys.reach`: `LinParamSys.reachFloat`, or `reachFloatInput` with `B`, `c` or `U`. -/
def handleLinParamSysReach (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reach" req ["A", "B", "c", "X0", "U", "tStart", "tFinal", "timeStep",
    "taylorTerms", "zonotopeOrder"]
  -- the system: `A` square, `B` and `c` optional
  let dA ← aux_intervalMat dops (← field req "A")
  if hA : dA.r = dA.c then
    let n := dA.r
    let A : Interval (Mat 𝕋 n n) := aux_square dA hA
    let mB : Σ m : Nat, Interval (Mat 𝕋 n m) ← match fieldOpt req "B" with
      | none => pure ⟨0, ⟨fun _ _ => FloatOps.zero, fun _ _ => FloatOps.zero⟩⟩
      | some j => do
        let d ← aux_intervalMat dops j
        if h : d.r = n then
          pure ⟨d.c, aux_rows d n h⟩
        else throw s!"`B` has {d.r} rows, expected {n}"
    let ⟨m, B⟩ := mB
    let c ← match fieldOpt req "c" with
      | none => pure (fun _ => FloatOps.zero : Vec 𝕋 n)
      | some j => parseVecFixed dops.readExact n j
    let sys : LinParamSys ℐ[𝕋] n := ⟨A, m, B, fun _ => 0⟩
    -- the time grid and the options, exactly as `linearSys.reach` reads them
    let X0 ← parseZonotopeFixed dops.readExact n (← field req "X0")
    let tStart := match fieldOpt req "tStart" with
      | none => (0 : ℚ)
      | some _ => 0
    let tStart ← match fieldOpt req "tStart" with
      | none => pure tStart
      | some _ => pure (aux_ratOf (← scalarField req "tStart"))
    let Δt ← dops.readExact "timeStep" (← scalarField req "timeStep")
    -- whole steps that cover the final time
    let tFinal := Reach.horizon tStart (aux_ratOf (← scalarField req "tFinal")) (ToRat.toRat Δt)
    let options : LinearSys.ReachFloatOptions 𝕋 :=
      { Δt := Δt, η := ← natField req "taylorTerms", ρ := ← natField req "zonotopeOrder" }
    let hasInput := (fieldOpt req "U").isSome || (fieldOpt req "B").isSome ||
      (fieldOpt req "c").isSome
    let fail := "reach: no admissible Taylor order was found, or `timeStep` is not positive, \
      or `tFinal` before `tStart`"
    -- an input set, `B` or an offset `c` is the input variant
    if hasInput then
      let U ← match fieldOpt req "U" with
        | some j => parseZonotopeFixed dops.readExact m j
        | none => pure (Zonotope.origin (𝕋 := 𝕋) m)
      let params : Reach.InputParams (Zonotope (Vec 𝕋 n)) (Zonotope (Vec 𝕋 sys.m)) ℚ :=
        { X₀ := X0, U := U, tStart := tStart, tFinal := tFinal }
      match sys.reachFloatInput c params options with
      | none => throw fail
      | some Rti => pure [("timeInterval", aux_zs dops Rti)]
    else
      let params : Reach.Params (Zonotope (Vec 𝕋 n)) ℚ :=
        { X₀ := X0, tStart := tStart, tFinal := tFinal }
      match sys.reachFloat params options with
      | none => throw fail
      | some Rti => pure [("timeInterval", aux_zs dops Rti)]
  else throw s!"`A` must be square, not {dA.r}×{dA.c}"

/-- `linParamSys.reachZono`: `LinParamSys.reachZonoFloat`, or `reachZonoVaryingFloat` where `type`
is `varying`; `timePoint` holds the sets at the ends of the steps. With `box`
`reachZonoUnboundedFloat`, `later` the sets of all later times. -/
def handleLinParamSysReachZono (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reachZono" req ["A", "B", "c", "X0", "U", "tStart", "tFinal", "timeStep",
    "taylorTerms", "zonotopeOrder", "type", "box", "boxSteps"]
  let varying ← match fieldOpt req "type" with
    | none | some (Json.str "constant") => pure false
    | some (Json.str "varying") => pure true
    | _ => throw "reachZono: `type` must be `constant` or `varying`"
  -- the system: a square matrix zonotope, a point input matrix, an optional offset
  let ⟨n, cols, A⟩ ← parseMatZonotope dops.readExact (← field req "A")
  let dU ← parseZonotope dops.readExact (← field req "U")
  if hA : cols = n then
    let A : Zonotope (Mat 𝕋 n n) := hA ▸ A
    let ⟨rows, B⟩ ← parseMatColsFixed dops.readExact dU.n (← field req "B")
    if hB : rows = n then
      let c : Vec 𝕋 n ← match fieldOpt req "c" with
        | none => pure fun _ => FloatOps.zero
        | some j => parseVecFixed dops.readExact n j
      let sys : LinParamSys 𝕄𝒵[𝕋] n := ⟨A, dU.n, ⟨0, hB ▸ B, Fin.elim0,
        Interval.point fun _ _ => FloatOps.zero⟩, fun _ => 0⟩
      let X0 ← parseZonotopeFixed dops.readExact n (← field req "X0")
      -- the time grid and the options
      let tStart ← match fieldOpt req "tStart" with
        | none => pure (0 : ℚ)
        | some _ => pure (aux_ratOf (← scalarField req "tStart"))
      let options : LinearSys.ReachFloatOptions 𝕋 :=
        { Δt := ← dops.readExact "timeStep" (← scalarField req "timeStep"),
          η := ← natField req "taylorTerms", ρ := ← natField req "zonotopeOrder" }
      let params := ⟨X0, dU.Z, tStart, aux_ratOf (← scalarField req "tFinal")⟩
      -- for all times, by a box the set returns to after `boxSteps` steps
      if let some bj := fieldOpt req "box" then
        unless varying do throw "reachZono: `box` goes with `type` `varying`"
        let I ← parseIntervalVecFixed dops.readExact n bj
        match sys.reachZonoUnboundedFloat c params options I (← natField req "boxSteps") with
        | none => throw "reachZono: the sets from the box do not return to it, it does not hold \
            X0, or a run failed"
        | some (first, later) =>
          return [("timeInterval", aux_zs dops (first.map (·.Rti))),
            ("timePoint", aux_zs dops (first.map (·.Rtp))),
            ("later", aux_zs dops (later.map (·.Rti)))]
      match if varying then sys.reachZonoVaryingFloat c params options
          else sys.reachZonoFloat c params options with
      | none => throw "reachZono: `A` must have one generator unless it varies, \
          (tFinal - tStart)/timeStep be a nonnegative integer, and an admissible Taylor order exist"
      | some Rs => pure [("timeInterval", aux_zs dops (Rs.map (·.Rti))),
          ("timePoint", aux_zs dops (Rs.map (·.Rtp)))]
    else throw s!"`B` has {rows} rows, expected {n}"
  else throw s!"`A` must be square, not {n}×{cols}"

/-- `linParamSys.errorSolution`: what an input in `V` adds to the state at the end of one step
at any `A` of the matrix zonotope, `LinParamSys.inputSolutionZonoFloat`; its order is checked. -/
private def aux_errorSolution (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "errorSolution" req ["A", "V", "timeStep", "taylorTerms"]
  let ⟨n, cols, A⟩ ← parseMatZonotope dops.readExact (← field req "A")
  if hA : cols = n then
    let A : Zonotope (Mat 𝕋 n n) := hA ▸ A
    let sys : LinParamSys 𝕄𝒵[𝕋] n := ⟨A, 0, ⟨0, fun _ j => Fin.elim0 j, Fin.elim0,
      Interval.point fun _ _ => FloatOps.zero⟩, fun _ => 0⟩
    let V ← parseZonotopeFixed dops.readExact n (← field req "V")
    let Δt ← dops.readExact "timeStep" (← scalarField req "timeStep")
    let η ← natField req "taylorTerms"
    if FloatOps.le Δt FloatOps.zero then throw "errorSolution: `timeStep` must be positive"
    if η < 2 || 1000 < η then throw "errorSolution: `taylorTerms` must be from 2 to 1000"
    let norm := MatExp.normUpperBound (Interval.smul Δt Δt sys.A.matInterval)
    let ratio := FloatOps.divUp norm (nsmulDown (η + 2) (FloatOps.one : 𝕋))
    if !FloatOps.le ratio (FloatOps.half FloatOps.one) then
      throw "errorSolution: `taylorTerms` is too small for this `timeStep`"
    pure [("Z", printZonotope dops.showExact (sys.inputSolutionZonoFloat Δt η V))]
  else throw s!"`A` must be square, not {n}×{cols}"

/-- Every op of this file, without the `linParamSys.` prefix. -/
def linParamSysOpNames : List String := [ "reach", "reachZono", "inputSeries",
  "inputSeriesConst", "inputSeriesSupplied", "inputSeriesVarying", "errorSolution" ]

/-- `op` of `linParamSys.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleLinParamSysOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "reach" => some (handleLinParamSysReach dops req)
  | "reachZono" => some (handleLinParamSysReachZono dops req)
  | "inputSeries" => some (handleInputSeries dops req)
  | "inputSeriesConst" => some (handleInputSeriesConst dops req)
  | "inputSeriesSupplied" => some (handleInputSeriesSupplied dops req)
  | "inputSeriesVarying" => some (handleInputSeriesVarying dops req)
  | "errorSolution" => some (aux_errorSolution dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
