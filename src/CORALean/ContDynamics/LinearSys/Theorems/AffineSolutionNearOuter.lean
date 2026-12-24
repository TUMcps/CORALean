module

public import CORALean.ContDynamics.LinearSys.Definitions.AffineFlow
public import CORALean.ContDynamics.LinearSys.Operations.AffineSolutionNear
public import CORALean.ContDynamics.LinearSys.Theorems.HomogeneousSolutionNearOuter
public import CORALean.ContDynamics.LinearSys.Theorems.ParticularConstantNearOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.AddMemPlus
public import CORALean.ContSet.Zonotope.Float.Theorems.EncloseCutOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.EqZeroOfIsOriginStored
public import CORALean.ContSet.Zonotope.Float.Theorems.MemPointZero
public import CORALean.ContSet.Zonotope.Float.Theorems.MulVecMemMtimes

@[expose] public section

/-!
# The affine solution of one step: outer enclosure

The flow from `x` under the constant input `u` lies in the set at the end of the step at `t = Δt`
and in the set over it for every `t`.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `η` – Taylor order
* `M` – matrices of the step
* `e` – stored exponential of the step
* `Φ` – stored matrix of the integral, if any
* `X` – start set
* `U` – set of constant inputs
* `x` – start state
* `u` – value of the input

## Hypotheses
* `hM` – matrices of the step
* `hx` – start state in the start set
* `hu` – value in the set of inputs

## Conclusion
* flow in both sets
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

theorem LinearSys.affineSolutionNear_outer (sys : LinearSys 𝕋 n) {Δt : 𝕋} {η : ℕ}
    {M : LinearSys.StepMatricesNear 𝕋 n} (hM : M ∈ sys.stepMatricesNear Δt η) (e : Mat 𝕋 n n)
    (Φ : Option (Mat 𝕋 n n)) {X U : Zonotope (Vec 𝕋 n)} {x u : Vec ℝ n} (hx : x ∈ X.toSet)
    (hu : u ∈ U.toSet) : -- --- CONCL ---
    sys.affineFlow x u (toReal Δt) ∈ (LinearSys.affineSolutionNear X
        (LinearSys.homogeneousSolutionNear e M X)
        (sys.particularConstantNear Δt η Φ M U)).timePoint.toSet ∧
      ∀ t, 0 ≤ t → t ≤ toReal Δt → sys.affineFlow x u t ∈ (LinearSys.affineSolutionNear X
        (LinearSys.homogeneousSolutionNear e M X)
        (sys.particularConstantNear Δt η Φ M U)).timeInterval.toSet := by -- --- PROOF ---
  obtain ⟨hΔt, -, -, -, hFG⟩ := sys.stepMatricesNear_spec M hM
  have hH := (sys.homogeneousSolutionNear_outer hM e hx).1
  have hP := (sys.particularConstantNear_outer hM Φ hu).1
  have hHP := Zonotope.add_mem_plus hH hP
  refine ⟨hHP, fun t h0 h1 => ?_⟩
  set A := Scalar.toRealMat sys.A
  set I := Real.MatExp.expIntegral A
  set lam := t / toReal Δt with hlam
  have hl0 : 0 ≤ lam := div_nonneg h0 hΔt.le
  have hl1 : lam ≤ 1 := (div_le_one hΔt).mpr h1
  -- the curvature of the input, `0` for the stored origin
  have hG : (I t - lam • I (toReal Δt)) *ᵥ u
      ∈ (sys.particularConstantNear Δt η Φ M U).curvature.toSet := by
    unfold LinearSys.particularConstantNear
    split
    · rename_i h
      have h0 := Zonotope.eq_zero_of_isOriginStored h hu
      subst h0
      exact Zonotope.mem_point_zero (Matrix.mulVec_zero _)
    · exact Zonotope.mulVec_mem_mtimes (hFG t h0 h1).2 hu
  have h := Zonotope.add_mem_plus (Zonotope.encloseCut_outer X _
    ⟨x, hx, _, hHP, 1 - lam, ⟨by linarith, by linarith⟩, by rw [sub_sub_cancel]⟩)
    (Zonotope.add_mem_plus (Zonotope.mulVec_mem_mtimes (hFG t h0 h1).1 hx) hG)
  have hs : sys.affineFlow x u t = ((1 - lam) • x + lam • (exp (toReal Δt • A) *ᵥ x
      + I (toReal Δt) *ᵥ u)) + ((exp (t • A) - 1 - lam • (exp (toReal Δt • A) - 1)) *ᵥ x
        + (I t - lam • I (toReal Δt)) *ᵥ u) := by
    simp only [LinearSys.affineFlow, Matrix.sub_mulVec, smul_mulVec, Matrix.one_mulVec, sub_smul,
      smul_sub, one_smul, smul_add]
    abel
  rw [hs]; exact h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
