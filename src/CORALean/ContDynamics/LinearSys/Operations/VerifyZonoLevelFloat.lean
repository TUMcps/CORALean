module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifyZonoLevel
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpBallFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.VerifyCorrectionInputFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.VerifyCorrectionStateFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyInputSolutionFloat
public import CORALean.ContSet.Interval.Float.Operations.MagnitudeMat
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LinearSys.verifyZonoLevelFloat`, the enclosures of one step size

Everything a step of size `Δt` of `LinearSys.verifyZonoStepFloat` needs besides the state:
`MatExp.expBallFloat` for `e^{AΔt}`, `LinearSys.verifyInputSolutionFloat` for the input's solution,
the correction matrices of the input and, for a full step, of the state. It depends on the system
and on `Δt` alone, so steps of one size share it. With `speed` it also holds the correction matrix
`[G]` of the input, from which the step bounds the curvature by the speed `A x + u₀`.

## Inputs
* `A` – float system matrix
* `s` – float scales of `A`
* `u₀` – float box of the constant input
* `MU` – float box of the generators of the input
* `Δt` – float step size
* `full` – whether the sets over the step are needed (else the correction matrix `[F]` is `0`)
* `speed` – whether a full step bounds the curvature from the speed `A x + u₀`

## Output
* the enclosures; none if `Δt ≤ 0` or one of them is not computed
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The input's boxes at `Δt`: none without an input, else `LinearSys.verifyInputSolutionFloat`
with its remainder at the level of `eps` (`tight`), and the box of `G u₀` (none without a constant
input). -/
@[step_of LinearSys.verifyZonoLevelFloat]
def LinearSys.step_verifyZonoInputFloat (A : Mat 𝕋 n n) (s : Vec 𝕋 n) (Δt : 𝕋)
    (u₀ : Interval (Mat 𝕋 n 1)) (MU : Interval (Mat 𝕋 n p)) :
    Option (LinearSys.VerifyInputSolution 𝕋 n p × Interval (Mat 𝕋 n 1)) :=
  let isZero := fun x : 𝕋 => le x zero && le zero x
  let hasU := !(List.finRange n).all fun l => isZero (u₀.inf l 0) && isZero (u₀.sup l 0)
  let hasM := !(List.finRange n).all fun l => (List.finRange p).all fun c =>
    isZero (MU.inf l c) && isZero (MU.sup l c)
  let I := if hasU || hasM then LinearSys.verifyInputSolutionFloat A s Δt u₀ MU true
    else some ⟨Interval.point fun _ _ => zero, [], Interval.point fun _ _ => zero, fun _ => zero⟩
  let g := if hasU then (MatExp.verifyCorrectionInputFloat A s Δt).map fun G =>
      (Interval.matMul G.2 u₀).materialiseMat
    else some (Interval.point fun _ _ => zero)
  match I, g with
  | some I, some g => some (I, g)
  | _, _ => none


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The ball of `e^{AΔt}`, the input's boxes and, for a full step, `[F]` and with `speed` `[G]`. -/
def LinearSys.verifyZonoLevelFloat (A : Mat 𝕋 n n) (s : Vec 𝕋 n) (u₀ : Interval (Mat 𝕋 n 1))
    (MU : Interval (Mat 𝕋 n p)) (Δt : 𝕋) (full speed : Bool) :
    Option (LinearSys.VerifyZonoLevel 𝕋 n p) :=
  if !ltStrict zero Δt then none else
  match MatExp.expBallFloat A s Δt with                                  -- e^{AΔt} ∈ D ± r
  | none => none
  | some (D, r) =>
  match LinearSys.step_verifyZonoInputFloat A s Δt u₀ MU with            -- the input's boxes
  | none => none
  | some (I, gu) =>
  match (if full then (MatExp.verifyCorrectionStateFloat A s Δt).map Prod.snd  -- F
      else some (Interval.point fun _ _ => zero)) with
  | none => none
  | some F =>
  if !(full && speed) then some ⟨Δt, D, r, I, gu, F, none⟩ else
  match MatExp.verifyCorrectionInputFloat A s Δt with                    -- G, for the speed
  | none => none
  | some G => some ⟨Δt, D, r, I, gu, F, some ⟨A, u₀, G.2⟩⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
