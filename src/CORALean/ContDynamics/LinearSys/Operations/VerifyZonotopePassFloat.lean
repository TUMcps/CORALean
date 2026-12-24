module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifyGridStep
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.BalanceScalesFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifySpecHoldsFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoLevelAnyFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoStepFloat

@[expose] public section

/-!
# `LinearSys.verifyZonotopePassFloat`, one pass of CORA's `priv_verifyRA_zonotope`, made sound

The steps `LinearSys.verifyZonoStepFloat` for `ẋ = Ax + Bu` on a given grid (CORA's tuning, not
checked). CORA's point `expm(AΔt)` becomes a ball (`MatExp.expBallFloat`), `e^{A t_k}` a product
`Φ` with a scaled error `φ`, the carried zonotope gets a scaled error `h`, and the varying input
keeps the remainder CORA drops. A full step's set is CORA's `linComb` with `F ⟨c, G⟩` and `G u_c`
as boxes plus the error ball, mapped by `C`, and each specification is checked on it. The
Gershgorin carry grows like `e^{t μ_S}` (`μ_S` the balanced log norm, large for a non-normal `A`);
with a Lyapunov certificate `(P, L, a, σ)` of `A` the errors are also carried in its weight, by
`e^{μΔt}` per step, and `h`, `φ` are the smaller of the two carries.

## Inputs
* `A` – float system matrix
* `c` – float center of the initial set
* `G` – float generators of the initial set
* `Bm` – float input matrix
* `uc` – float center of the input set
* `GU` – float generators of the input set
* `C` – float output matrix
* `specs` – float safe and unsafe sets in the output space
* `cert` – Lyapunov certificate `(P, L, a, σ)` of `A`, if any
* `speed` – whether the curvature of a step is bounded from the speed `A x + u`
* `grid` – the steps, from CORA's tuning

## Output
* per step, for a step computed in full, its output set and which specifications hold on it (a
  flag `false` is undecided: no certificate, never read as disjoint); none if a step's enclosures
  are not computed, the scales are not positive or a step leaves the weight's range
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       18-November-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m k p q : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- One step of the grid: the state at `t_{k+1}`, and for a step computed in full its output set
with the flags of the specifications. -/
@[step_of LinearSys.verifyZonotopePassFloat]
def LinearSys.step_verifyZonoGridStepFloat (A : Mat 𝕋 n n) (s : Vec 𝕋 n)
    (u₀ : Interval (Mat 𝕋 n 1)) (MU : Interval (Mat 𝕋 n p)) (C : Mat 𝕋 q n)
    (specs : List (LinearSys.VerifySpecSet 𝕋 q))
    (cert : Option (Krylov.LyapunovCertificateFloat 𝕋)) (speed : Bool)
    (st : LinearSys.VerifyZonoState 𝕋 n m) (g : LinearSys.VerifyGridStep 𝕋) :
    Option (Option (LinearSys.VerifyZono 𝕋 q × List Bool) × LinearSys.VerifyZonoState 𝕋 n m) :=
  match LinearSys.verifyZonoLevelAnyFloat A s u₀ MU g.Δt g.full speed with        -- its enclosures
  | none => none
  | some L =>
  match LinearSys.verifyZonoStepFloat s C cert g.full g.budget L st with  -- the step
  | none => none
  | some r => some (r.sets.map fun S => (S.2.1, specs.map (LinearSys.verifySpecHoldsFloat S.2.1)),
      r.state)

/-- The steps of the grid in order, the outputs so far in `acc` (latest first). -/
@[step_of LinearSys.verifyZonotopePassFloat]
def LinearSys.step_verifyZonoStepsFloat (A : Mat 𝕋 n n) (s : Vec 𝕋 n)
    (u₀ : Interval (Mat 𝕋 n 1)) (MU : Interval (Mat 𝕋 n p)) (C : Mat 𝕋 q n)
    (specs : List (LinearSys.VerifySpecSet 𝕋 q))
    (cert : Option (Krylov.LyapunovCertificateFloat 𝕋)) (speed : Bool) :
    LinearSys.VerifyZonoState 𝕋 n m → List (LinearSys.VerifyGridStep 𝕋) →
      List (Option (LinearSys.VerifyZono 𝕋 q × List Bool)) →
      Option (List (Option (LinearSys.VerifyZono 𝕋 q × List Bool)))
  | _, [], acc => some acc.reverse
  | st, g :: gs, acc =>
    match LinearSys.step_verifyZonoGridStepFloat A s u₀ MU C specs cert speed st g with
    | none => none
    | some (o, st') => LinearSys.step_verifyZonoStepsFloat A s u₀ MU C specs cert speed st' gs
        (o :: acc)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The pass: the scales, the input boxes `[B u_c]` and `[B G_U]`, then the steps of the grid from
`⟨c, G⟩` at `t = 0` with `Φ = I`. -/
def LinearSys.verifyZonotopePassFloat (A : Mat 𝕋 n n) (c : Vec 𝕋 n) (G : Mat 𝕋 n m)
    (Bm : Mat 𝕋 n k) (uc : Vec 𝕋 k) (GU : Mat 𝕋 k p) (C : Mat 𝕋 q n)
    (specs : List (LinearSys.VerifySpecSet 𝕋 q)) (cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋))
    (speed : Bool) (grid : List (LinearSys.VerifyGridStep 𝕋)) :
    Option (List (Option (LinearSys.VerifyZono 𝕋 q × List Bool))) :=
  let s := (MatExp.balanceScalesFloat A).sup                                   -- the scales
  let wt := cert.map fun (P, L, a, σ) => Krylov.lyapunovCertificateFloat A P L a σ  -- `A`'s weight
  let u₀ : Interval (Mat 𝕋 n 1) :=                                       -- [B u_c]
    (⟨matMulDown Bm fun j _ => uc j, matMulUp Bm fun j _ => uc j⟩ : Interval _).materialiseMat
  let MU : Interval (Mat 𝕋 n p) := (⟨matMulDown Bm GU, matMulUp Bm GU⟩ : Interval _).materialiseMat
  if !(List.finRange n).all fun i => ltStrict zero (s i) then none else
  LinearSys.step_verifyZonoStepsFloat A s u₀ MU C specs wt speed
    ⟨c, G, zero, fun i j => if i = j then one else zero, zero, [], fun _ => zero, zero, zero,
      zero⟩ grid []

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
