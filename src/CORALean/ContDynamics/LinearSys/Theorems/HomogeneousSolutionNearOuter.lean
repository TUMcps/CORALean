module

public import CORALean.ContDynamics.LinearSys.Operations.HomogeneousSolutionNear
public import CORALean.ContDynamics.LinearSys.Theorems.StepMatricesNearSpec
public import CORALean.ContSet.Zonotope.Float.Theorems.AddMemPlus
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.EncloseCutOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesNearOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MulVecMemMtimes

@[expose] public section

/-!
# The homogeneous solution of one step: outer enclosure

`e^{AΔt} x` lies in the set at the end of the step and `e^{At} x` in the set over it, for every
stored matrix `e`.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `η` – Taylor order
* `M` – matrices of the step
* `e` – stored exponential of the step
* `X` – start set
* `x` – start state

## Hypotheses
* `hM` – matrices of the step
* `hx` – start state in the start set

## Conclusion
* solution in both sets
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike Pointwise Matrix
open NormedSpace (exp)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.homogeneousSolutionNear_outer (sys : LinearSys 𝕋 n) {Δt : 𝕋} {η : ℕ}
    {M : LinearSys.StepMatricesNear 𝕋 n} (hM : M ∈ sys.stepMatricesNear Δt η) (e : Mat 𝕋 n n)
    {X : Zonotope (Vec 𝕋 n)} {x : Vec ℝ n} (hx : x ∈ X.toSet) : -- --- CONCL ---
    exp (toReal Δt • Scalar.toRealMat sys.A) *ᵥ x
        ∈ (LinearSys.homogeneousSolutionNear e M X).timePoint.toSet ∧
      ∀ t, 0 ≤ t → t ≤ toReal Δt → exp (t • Scalar.toRealMat sys.A) *ᵥ x
        ∈ (LinearSys.homogeneousSolutionNear e M X).timeInterval.toSet := by -- --- PROOF ---
  obtain ⟨hΔt, -, hW, hE, hFG⟩ := sys.stepMatricesNear_spec M hM
  have hH := Zonotope.mtimesNear_outer e hE hx
  refine ⟨hH, fun t h0 h1 => ?_⟩
  set lam := t / toReal Δt with hlam
  have hl0 : 0 ≤ lam := div_nonneg h0 hΔt.le
  have hl1 : lam ≤ 1 := (div_le_one hΔt).mpr h1
  have h := Zonotope.add_mem_plus (Zonotope.encloseCut_outer X _
    ⟨x, hx, _, hH, 1 - lam, ⟨by linarith, by linarith⟩, by rw [sub_sub_cancel]⟩)
    (Zonotope.mulVec_mem_mtimes (hFG t h0 h1).1 hx)
  have hs : exp (t • Scalar.toRealMat sys.A) *ᵥ x = (1 - lam) • x
      + lam • (exp (toReal Δt • Scalar.toRealMat sys.A) *ᵥ x)
      + (exp (t • Scalar.toRealMat sys.A) - 1
        - lam • (exp (toReal Δt • Scalar.toRealMat sys.A) - 1)) *ᵥ x := by
    simp only [Matrix.sub_mulVec, smul_mulVec, Matrix.one_mulVec, sub_smul, smul_sub, one_smul]
    abel
  rw [hs]; exact h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
