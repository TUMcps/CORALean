import CORALean.ContDynamics.LinProbSys.Operations.ProbStepFloat
import CORALean.Examples.Oracle.Ops.LinearSysOps

/-!
# The steps of a linear system with white noise

`linProbSys.step` is `LinProbSys.probStepFloat`, one step from the means `x0`, `G0` and the
covariance `sigma`; `linProbSys.noiseCovariance` the definition of its name. The wire shapes are in
`experiments/oracle/README.md`.

## Inputs
* none

## Output
* the names of the ops; `handleLinProbSysOp` runs one of them
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The square matrix `A` of the request. -/
private def aux_system (dops : DtypeOps 𝕋) (req : Json) : Except String (Σ n : Nat, Mat 𝕋 n n) := do
  let dA ← parseMatDyn dops.readExact (← field req "A")
  if h : dA.r = dA.c then pure ⟨dA.r, cast (congrArg (Mat 𝕋 dA.r) h.symm) dA.M⟩
  else throw s!"`A` must be square, got {dA.r}×{dA.c}"

/-- A float of the request. -/
private def aux_number (dops : DtypeOps 𝕋) (req : Json) (name : String) : Except String 𝕋 := do
  dops.readExact name (← scalarField req name)

/-- `linProbSys.noiseCovariance`. -/
private def aux_noise (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "noiseCovariance" req ["A", "C", "time", "halvings", "order"]
  let ⟨n, A⟩ ← aux_system dops req
  let ⟨_, C⟩ ← parseMatRowsFixed dops.readExact n (← field req "C")
  match LinProbSys.noiseCovarianceFloat A C (← aux_number dops req "time")
      (← natField req "halvings") (← natField req "order") with
  | none => throw "noiseCovariance: the series of the exponential does not converge"
  | some (N, F) =>
    if !noNaN (𝕋 := 𝕋) (N.inf, N.sup, F.inf, F.sup) then throw "noiseCovariance: a float is NaN"
    else pure [("noise", printIntervalMat dops.showExact N),
      ("flow", printIntervalMat dops.showExact F),
      ("above", printMat dops.showExact N.loewnerUpper)]

/-- `linProbSys.step`. -/
private def aux_step (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "step" req ["A", "x0", "G0", "sigma", "gamma", "B", "uc", "GU", "C", "P", "L", "a",
    "growth", "timeStep", "zonotopeOrder", "curvature", "halvings", "order", "precision"]
  let ⟨n, A⟩ ← aux_system dops req
  -- the laws at the start, the noise and the inputs
  let x0 ← parseVecFixed dops.readExact n (← field req "x0")
  let ⟨_, G0⟩ ← parseMatRowsFixed dops.readExact n (← field req "G0")
  let ⟨rows, S⟩ ← parseMatColsFixed dops.readExact n (← field req "sigma")
  if h : rows = n then
    let ⟨_, C⟩ ← parseMatRowsFixed dops.readExact n (← field req "C")
    let ⟨_, Bm, uc, ⟨_, GU⟩⟩ ← parseVerifyZonoInput dops n req
    let cert ← parseLyapunovCert dops n req
    -- the step
    match LinProbSys.probStepFloat A Bm C x0 G0 (h ▸ S) (← aux_number dops req "gamma") uc GU cert
        (← parseCurvatureSpeed req) (← aux_number dops req "timeStep")
        (← natField req "zonotopeOrder") (← natField req "halvings") (← natField req "order")
        (← natField req "precision") with
    | none => throw "step: `timeStep` is not positive or the step has no enclosure"
    | some ((Z, S₁), (Ze, S₂)) =>
      if !noNaN (𝕋 := 𝕋) (Z, S₁, Ze, S₂) then throw "step: a float is NaN"
      else pure [("timeInterval", printZonotope dops.showExact Z),
        ("sigmaInterval", printMat dops.showExact S₁),
        ("timePoint", printZonotope dops.showExact Ze), ("sigmaPoint", printMat dops.showExact S₂)]
  else throw s!"`sigma` has {rows} rows, expected {n}"


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The ops of `linProbSys.` served here, without the prefix. -/
def linProbSysOpNames : List String := ["noiseCovariance", "step"]

/-- `op` of `linProbSys.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleLinProbSysOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "noiseCovariance" => some (aux_noise dops req)
  | "step" => some (aux_step dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
