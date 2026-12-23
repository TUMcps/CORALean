module

public import CORALean.ContDynamics.LinearSys.Definitions.SubstepNode
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.Basic
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntegral
public import CORALean.Global.Float.SoundFloatArithmetic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

/-!
# What the matrices at a substep hold

`e^{At}` and `∫₀ᵗ e^{As} ds` lie within the radii of the float matrices in the balanced norm of the
scales `s`, and `t / Δt` between the two fractions.

## Inputs
* `A` – system matrix
* `s` – scales
* `Δt` – step size
* `t` – time of the substep
* `N` – float matrices of the substep

## Output
* whether they hold those of the time `t`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The node `N` holds the matrices at the time `t` of a step `Δt`. -/
def LinearSys.IsSubstepNode (A : Mat ℝ n n) (s : Vec ℝ n) (Δt t : ℝ)
    (N : LinearSys.SubstepNode 𝕋 n) : Prop :=
  ‖Real.MatExp.scaleConj s (exp (t • A) - toRealMat N.E.1)‖ ≤ toReal N.E.2 ∧
    ‖Real.MatExp.scaleConj s (Real.MatExp.expIntegral A t - toRealMat N.Γ.1)‖ ≤ toReal N.Γ.2 ∧
    toReal N.θ.1 ≤ t / Δt ∧ t / Δt ≤ toReal N.θ.2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
