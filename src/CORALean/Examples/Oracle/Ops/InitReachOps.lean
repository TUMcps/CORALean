import CORALean.ContDynamics.LinearSys.Operations.AffineSolutionNear
import CORALean.ContDynamics.LinearSys.Operations.HomogeneousSolutionNear
import CORALean.ContDynamics.LinearSys.Operations.ParticularConstantNear
import CORALean.ContDynamics.LinearSys.Operations.ReachRunNear
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# The steps of a linear system in CORA.cpp's order

`linearSys.initReachPost`: `initReach` and the calls of `post` after it, for `standard` and
`wrapping_free`, the sets and the state of every step (`reachRunNear_outer`).
`linearSys.stepSolutions`: the solutions of one step, homogeneous, time-varying, constant and affine
(`homogeneousSolutionNear_outer`, `inputReach_subset_particularTimeVaryingNear`,
`particularConstantNear_outer`, `affineSolutionNear_outer`). Every dtype; at `nearest` the centers
and the generators are CORA.cpp's. The exponential `eAdt` and the integral matrix are the caller's:
their distance from the certified enclosure is in the error boxes. Fields: the README.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields or an error message
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The matrix `name` with `r` rows. -/
private def aux_rowsOf (dops : DtypeOps 𝕋) (r : Nat) (name : String) (req : Json) :
    Except String (Σ c : Nat, Mat 𝕋 r c) := do
  parseMatRowsFixed dops.readExact r (← field req name)

/-- The square matrix `name` of the dimension `n`. -/
private def aux_square (dops : DtypeOps 𝕋) (n : Nat) (name : String) (req : Json) :
    Except String (Mat 𝕋 n n) := do
  let ⟨c, M⟩ ← aux_rowsOf dops n name req
  if h : c = n then pure (h ▸ M) else throw s!"`{name}` has {c} columns, expected {n}"

/-- The system matrix, its dimension, and the step size. -/
private def aux_system (dops : DtypeOps 𝕋) (req : Json) :
    Except String ((Σ n : Nat, LinearSys 𝕋 n) × 𝕋) := do
  let n ← natField (← field req "A") "rows"
  let A ← aux_square dops n "A" req
  -- no input map, offset, output or disturbance: the inputs come in the state space
  let sys : LinearSys 𝕋 n := ⟨0, 0, 0, 0, A, fun _ j => j.elim0, fun _ => zero, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun _ j => j.elim0, fun i => i.elim0⟩
  pure (⟨n, sys⟩, ← dops.readExact "timeStep" (← scalarField req "timeStep"))

/-- The zonotope `name` of the dimension `n`, if the request has one. -/
private def aux_zonoOpt (dops : DtypeOps 𝕋) (n : Nat) (name : String) (req : Json) :
    Except String (Option (Zonotope (Vec 𝕋 n))) :=
  match fieldOpt req name with
  | none => pure none
  | some j => some <$> parseZonotopeFixed dops.readExact n j

/-- What a refused step names. -/
private def aux_refused : String :=
  "refused: `timeStep` must be positive, `taylorTerms` at least 2, the step at most 128 halvings \
    long, and the input set `U` centered at 0 (its center belongs to `u`)"

/-- The three sets of a solution. -/
private def aux_solution (dops : DtypeOps 𝕋) {n : Nat} (s : LinearSys.StepSolutionNear 𝕋 n) :
    Json :=
  Json.mkObj [("timePoint", printZonotope dops.showExact s.timePoint),
    ("timeInterval", printZonotope dops.showExact s.timeInterval),
    ("curvature", printZonotope dops.showExact s.curvature)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `linearSys.initReachPost`: `LinearSys.reachRunNear` for the inputs `B U` and `B u`. -/
def handleInitReachPost (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "initReachPost" req ["A", "B", "X", "U", "u", "eAdt", "timeStep", "taylorTerms",
    "zonotopeOrder", "wrappingFree", "steps"]
  let (⟨n, sys⟩, Δt) ← aux_system dops req
  let X ← parseZonotopeFixed dops.readExact n (← field req "X")
  let e ← aux_square dops n "eAdt" req
  let k ← natField req "steps"
  if k = 0 || 1000 < k then throw "`steps` must be from 1 to 1000"
  -- the inputs in the state space, `B U` and the point `B u`
  let origin : Zonotope (Vec 𝕋 n) := Zonotope.point fun _ => zero
  let (V, p) ← match fieldOpt req "B" with
    | none =>
      if (fieldOpt req "U").isSome || (fieldOpt req "u").isSome then throw "an input needs `B`"
      pure (origin, none)
    | some _ => do
      let ⟨m, B⟩ ← aux_rowsOf dops n "B" req
      let V := (← aux_zonoOpt dops m "U" req).map fun U => (Zonotope.mtimes B U).materialise
      let p ← match fieldOpt req "u" with
        | none => pure none
        | some j => do
          let u ← parseVecFixed dops.readExact m j
          pure (some (Zonotope.mtimes B (Zonotope.point u)).materialise)
      pure (V.getD origin, p)
  let wf ← match fieldOpt req "wrappingFree" with
    | none => pure false
    | some j => j.getBool?
  -- the sets of every step with its state
  match sys.reachRunNear Δt (← natField req "taylorTerms") e (← natField req "zonotopeOrder")
      wf X V p (k - 1) with
  | none => throw aux_refused
  | some L =>
    let Z := printZonotope (n := n) dops.showExact
    pure [("steps", Json.arr (L.toArray.map fun r => Json.mkObj [("timeInterval", Z r.Rti),
      ("timePoint", Z r.Rtp), ("hom", Z r.state.hom), ("homTp", Z r.state.homTp),
      ("aux", Z r.state.aux), ("par", Z r.state.par), ("trans", Z r.state.trans)]))]

/-- `linearSys.stepSolutions`: the solutions of one step from `X`, `V` and `P`. -/
def handleStepSolutions (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "stepSolutions" req ["A", "X", "V", "P", "eAdt", "integral", "timeStep",
    "taylorTerms"]
  let (⟨n, sys⟩, Δt) ← aux_system dops req
  let η ← natField req "taylorTerms"
  let some M := sys.stepMatricesNear Δt η | throw aux_refused
  -- the homogeneous solution of the start set and the one of the time-varying input
  let H ← match ← aux_zonoOpt dops n "X" req with
    | none => pure none
    | some X => pure (some (X, LinearSys.homogeneousSolutionNear (← aux_square dops n "eAdt" req)
        M X))
  let V := (← aux_zonoOpt dops n "V" req).map fun V => sys.particularTimeVaryingNear Δt η M V
  -- the constant input, by the stored integral if the request has one
  let Φ ← match fieldOpt req "integral" with
    | none => pure none
    | some _ => some <$> aux_square dops n "integral" req
  let P := (← aux_zonoOpt dops n "P" req).map fun P => sys.particularConstantNear Δt η Φ M P
  let opt (name : String) (j : Option Json) := (name, j.getD Json.null)
  pure [opt "homogeneous" (H.map fun H => aux_solution dops H.2),
    opt "timeVarying" (V.map (printZonotope dops.showExact)),
    opt "constant" (P.map (aux_solution dops)),
    opt "affine" (H.bind fun H => P.map fun P =>
      aux_solution dops (LinearSys.affineSolutionNear H.1 H.2 P))]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
