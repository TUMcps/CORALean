module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifyZonoLevel
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.Basic
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntegral
public import CORALean.ContDynamics.LinearSys.Operations.InputReach
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# What the enclosures of a step size of the zonotope reach hold

The enclosures `L` of the step size `Δt = L.Δt > 0` for `ẋ = Ax + u₀ + M β(t)`, `β(t) ∈ [-1, 1]ᵖ`,
in the scales `s`:
* `‖S⁻¹(e^{AΔt} - D)S‖ ≤ r`;
* `∫₀^Δt e^{σA} dσ u₀ ∈ w`, and every point the varying input reaches within `Δt` is `Σᵢ Xᵢ bᵢ + y`
  with matrices `Xᵢ` of the boxes `Vᵢ`, coefficients in `[-1, 1]` and `|y_l| ≤ ρ_l`;
* `(∫₀^τ - (τ/Δt) ∫₀^Δt) e^{σA} dσ u₀ ∈ gu` for every `τ ∈ [0, Δt]`;
* for a full step, `e^{τA} - 1 - (τ/Δt) (e^{AΔt} - 1) ∈ F` for every `τ ∈ [0, Δt]`;
* `speed`, if any, holds `A`, `u₀` and `(∫₀^τ - (τ/Δt) ∫₀^Δt) e^{σA} dσ` for every such `τ`.

## Inputs
* `sys` – linear system
* `s` – scales
* `u₀` – constant input
* `M` – generators of the varying input
* `full` – whether the correction matrix of the state is claimed
* `L` – the enclosures

## Output
* whether they hold what the step needs
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n p : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The enclosures `L` hold `e^{AΔt}`, the input's solution and the curvatures at `Δt > 0`. -/
def LinearSys.IsVerifyZonoLevel (sys : LinearSys 𝕋 n) (s : Vec ℝ n) (u₀ : Mat ℝ n 1)
    (M : Mat ℝ n p) (full : Bool) (L : LinearSys.VerifyZonoLevel 𝕋 n p) : Prop :=
  let A := toRealMat sys.A
  let Δt := toReal L.Δt
  0 < Δt ∧
  ‖Real.MatExp.scaleConj s (exp (Δt • A) - toRealMat L.D)‖ ≤ toReal L.r ∧
  (Real.MatExp.expIntegral A Δt * u₀ ∈ L.I.w.toSet ∧
    ∃ X : Fin L.I.V.length → Mat ℝ n p, (∀ i, X i ∈ (L.I.V[i.1]).toSet) ∧
      ∀ z ∈ sys.inputReach (S := ExactSet) ((fun β => M *ᵥ β) '' Set.Icc (-1) 1) Δt,
        ∃ b : Fin L.I.V.length → Fin p → ℝ, (∀ i c, |b i c| ≤ 1) ∧ ∃ y : Vec ℝ n,
          (∀ l, |y l| ≤ toReal (L.I.ρ l)) ∧ z = (∑ i, X i *ᵥ b i) + y) ∧
  (∀ τ : ℝ, 0 ≤ τ → τ ≤ Δt →
    (Real.MatExp.expIntegral A τ - (τ / Δt) • Real.MatExp.expIntegral A Δt) * u₀ ∈ L.gu.toSet) ∧
  (full = true → ∀ τ : ℝ, 0 ≤ τ → τ ≤ Δt →
    exp (τ • A) - 1 - (τ / Δt) • (exp (Δt • A) - 1) ∈ L.F.toSet) ∧
  ∀ S ∈ L.speed, toRealMat S.A = A ∧ u₀ ∈ S.u₀.toSet ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ Δt →
    Real.MatExp.expIntegral A τ - (τ / Δt) • Real.MatExp.expIntegral A Δt ∈ S.G.toSet

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
