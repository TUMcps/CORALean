import CORALean.Global.TrajectoryFloat
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.WireScalars

/-!
# `global.trajectory`: CORA.cpp's trajectories

`T` is a trajectory `{u, x, y, t, timeStep}`: `u` (M, K, m), `x` and `y` (M, S, K, n) as nested
lists of scalars, each optional; `t` the time points (possibly empty), `timeStep` optional. The
reply: `T` (`t`, `timeStep`, `constant`, `M`, `S`, `K`) or `raised`, `pointsAt` and `outputsAt`
(per time point), `initialState`, `dataPoints` (`x`, `xNext`, `dx`, `u`; `derivatives`),
`uniform` (with `uniform`: the time step or `null`), `concat` (of `T` and the trajectories of
`parts`), `fromPoints` (of `points`). An operation that raises answers `{raised}`.
`TrajectoryFloat.lean`; `nearest` only.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A list of `what`, each read by `f`. -/
private def aux_list {α : Type} (j : Json) (what : String) (f : Json → Except String α) :
    Except String (Array α) :=
  match j with
  | Json.arr xs => xs.mapM f
  | _ => throw s!"trajectory: `{what}` must be a list"

/-- A matrix as a list of rows of scalars. -/
private def aux_mat (dops : DtypeOps 𝕋) (j : Json) : Except String (TrajMat 𝕋) :=
  aux_list j "a matrix" fun row => aux_list row "a row" (readFloatScalar dops "entry")

/-- The matrix for the wire. -/
private def aux_showMat (dops : DtypeOps 𝕋) (A : TrajMat 𝕋) : Json :=
  Json.arr (A.map (showFloatScalars dops))

/-- A trajectory's arrays for the wire. -/
private def aux_show4 (dops : DtypeOps 𝕋) (a : Array (Array (TrajMat 𝕋))) : Json :=
  Json.arr (a.map fun am => Json.arr (am.map (aux_showMat dops)))

/-- An optional field. -/
private def aux_opt {α : Type} (j : Json) (name : String) (f : Json → Except String α) :
    Except String (Option α) :=
  match fieldOpt j name with
  | none | some Json.null => pure none
  | some v => some <$> f v

/-- The trajectory in `j`, made by CORA.cpp's constructor, or the error it raises. -/
private def aux_make (dops : DtypeOps 𝕋) (j : Json) :
    Except String (Except String (TrajectoryData 𝕋)) := do
  let u ← aux_opt j "u" (aux_list · "u" (aux_mat dops))
  let four := fun (v : Json) => aux_list v "x" fun r => aux_list r "x" (aux_mat dops)
  let x ← aux_opt j "x" four
  let y ← aux_opt j "y" four
  let t ← aux_list ((fieldOpt j "t").getD (Json.arr #[])) "t" (readFloatScalar dops "t")
  let dt ← aux_opt j "timeStep" (readFloatScalar dops "timeStep")
  pure (trajectoryMakeFloat u x y t dt)

/-- The whole trajectory for the wire. -/
private def aux_showT (dops : DtypeOps 𝕋) (T : TrajectoryData 𝕋) : Json :=
  let opt := fun {α : Type} (f : α → Json) (a : Option α) => a.map f |>.getD Json.null
  Json.mkObj [("t", showFloatScalars dops T.t), ("timeStep", showFloatScalar dops T.timeStep),
    ("constant", Json.bool T.constant), ("M", Json.num (T.M : Nat)), ("S", Json.num (T.S : Nat)),
    ("K", Json.num (T.K : Nat)),
    ("u", opt (fun u => Json.arr (u.map (aux_showMat dops))) T.u),
    ("x", opt (aux_show4 dops) T.x), ("y", opt (aux_show4 dops) T.y)]

/-- A result, or the error it raised. -/
private def aux_result {α : Type} (f : α → Json) : Except String α → Json
  | .ok a => f a
  | .error e => Json.mkObj [("raised", Json.str e)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `global.trajectory`: see the module docstring. -/
def handleTrajectory (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "trajectory" req ["T", "derivatives", "uniform", "parts", "points"]
  if dops.guaranteed then
    throw s!"trajectory: not served at the guaranteed dtype `{dops.label}`: CORA.cpp's tests of \
      the time points branch on rounded values; use dtype `nearest`"
  let made ← aux_make dops (← field req "T")
  -- 1. the points of each time point, the initial state, the data points
  let pointsAt := fun (a : Option (Array (Array (TrajMat 𝕋)))) =>
    match a with
    | some a => Json.arr ((List.range ((a.getD 0 #[]).getD 0 #[]).size).toArray.map fun k =>
        aux_showMat dops (trajectoryPointsAtFloat a k))
    | none => Json.null
  let derivatives := (fieldOpt req "derivatives" >>= (·.getBool? |>.toOption)).getD false
  let fields := match made with
    | .error e => [("raised", Json.str e)]
    | .ok T =>
      [("T", aux_showT dops T), ("pointsAt", pointsAt T.x), ("outputsAt", pointsAt T.y),
        ("initialState", (T.x.map fun x => aux_showMat dops (trajectoryInitialStateFloat x)).getD
          Json.null),
        ("dataPoints", aux_result (fun (x, xn, dx, u) => Json.mkObj [("x", aux_showMat dops x),
          ("xNext", aux_showMat dops xn), ("dx", (dx.map (aux_showMat dops)).getD Json.null),
          ("u", (u.map (aux_showMat dops)).getD Json.null)])
          (trajectoryDataPointsFloat T derivatives))]
  -- 2. the uniform time step, if asked
  let uniform ← match made, fieldOpt req "uniform" with
    | .ok T, some v => do
      let dt ← if v == Json.null then pure none else some <$> readFloatScalar dops "uniform" v
      pure [("uniform", aux_result (aux_showT dops) (trajectoryUniformFloat T dt))]
    | _, _ => pure []
  -- 3. the parts joined after T, if given
  let concat ← match made, fieldOpt req "parts" with
    | .ok T, some ps => do
      let parts ← aux_list ps "parts" (aux_make dops)
      pure [("concat", aux_result (aux_showT dops) (do
        let parts ← parts.mapM id
        trajectoryConcatFloat (#[T] ++ parts)))]
    | _, _ => pure []
  -- 4. the states of points per time point
  let fromPoints ← match fieldOpt req "points" with
    | some ps => do
      let points ← aux_list ps "points" (aux_mat dops)
      pure [("fromPoints", aux_show4 dops (trajectoryFromPointsFloat points))]
    | none => pure []
  pure (fields ++ uniform ++ concat ++ fromPoints)

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
