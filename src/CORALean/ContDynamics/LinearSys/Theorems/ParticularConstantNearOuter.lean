module

public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpIntegralSubSumMemRemainderFloat
public import CORALean.ContDynamics.LinearSys.Operations.ParticularConstantNear
public import CORALean.ContDynamics.LinearSys.Theorems.StepMatricesNearSpec
public import CORALean.ContDynamics.LinearSys.Theorems.SumMemIntegralSumNear
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.AddMemPlus
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.EncloseCutOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.EqZeroOfIsOriginStored
public import CORALean.ContSet.Zonotope.Float.Theorems.MemPointZero
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesNearOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MulVecMemMtimes

@[expose] public section

/-!
# The solution of a constant input: outer enclosure

`∫₀ᵗ e^{As} ds u` lies in the set at the end of the step at `t = Δt` and in the set over it for
every `t`, for every stored matrix of the integral: the integral is a point between the origin and
its end plus the curvature.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `η` – Taylor order
* `M` – matrices of the step
* `Φ` – stored matrix of the integral, if any
* `U` – set of constant inputs
* `u` – value of the input

## Hypotheses
* `hM` – matrices of the step
* `hu` – value in the set of inputs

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

theorem LinearSys.particularConstantNear_outer (sys : LinearSys 𝕋 n) {Δt : 𝕋} {η : ℕ}
    {M : LinearSys.StepMatricesNear 𝕋 n} (hM : M ∈ sys.stepMatricesNear Δt η)
    (Φ : Option (Mat 𝕋 n n)) {U : Zonotope (Vec 𝕋 n)} {u : Vec ℝ n}
    (hu : u ∈ U.toSet) : -- --- CONCL ---
    Real.MatExp.expIntegral (Scalar.toRealMat sys.A) (toReal Δt) *ᵥ u
        ∈ (sys.particularConstantNear Δt η Φ M U).timePoint.toSet ∧
      ∀ t, 0 ≤ t → t ≤ toReal Δt →
        Real.MatExp.expIntegral (Scalar.toRealMat sys.A) t *ᵥ u
          ∈ (sys.particularConstantNear Δt η Φ M U).timeInterval.toSet := by -- --- PROOF ---
  obtain ⟨hΔt, -, hW, hE, hFG⟩ := sys.stepMatricesNear_spec M hM
  unfold LinearSys.particularConstantNear
  split
  · rename_i h
    have h0 := Zonotope.eq_zero_of_isOriginStored h hu
    subst h0
    exact ⟨Zonotope.mem_point_zero (Matrix.mulVec_zero _), fun t _ _ => Zonotope.mem_point_zero
        (Matrix.mulVec_zero _)⟩
  -- the exact sum and the tail in their boxes
  have hS := sys.sum_mem_integralSumNear hΔt M.T η
  have hR := MatExp.expIntegral_sub_sum_mem_intervalInputRemainderEntrywise
      (Scalar.toRealMat sys.A) hΔt hW
  set P := ∑ i ∈ Finset.range (η + 1),
    Real.MatExp.particularCoeff (Scalar.toRealMat sys.A) (toReal Δt) i
  set I := Real.MatExp.expIntegral (Scalar.toRealMat sys.A) with hI
  dsimp only
  have hP : I (toReal Δt) *ᵥ u ∈ (match Φ with
      | some Φ => Zonotope.mtimesNear Φ (Interval.matPlus (sys.integralSumNear Δt M.T η).2
          (MatExp.intervalInputRemainderEntrywise Δt M.W)).materialiseMat U
      | none => Plus.plus (Zonotope.mtimesNear (sys.integralSumNear Δt M.T η).1
          (sys.integralSumNear Δt M.T η).2 U)
        (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋])
          (MatExp.intervalInputRemainderEntrywise Δt M.W) U) : Zonotope (Vec 𝕋 n)).toSet := by
    have e1 : I (toReal Δt) = P + (I (toReal Δt) - P) := by abel
    -- the integral is the sum plus the tail
    cases Φ with
    | none =>
      rw [e1, Matrix.add_mulVec]
      exact Zonotope.add_mem_plus (Zonotope.mtimesNear_outer _ hS hu) (Zonotope.mulVec_mem_mtimes
          hR hu)
    | some Φ =>
      refine Zonotope.mtimesNear_outer _ ?_ hu
      rw [Interval.materialiseMat_eq, e1]
      exact Interval.matPlus_outer _ _ hS hR
  refine ⟨hP, fun t h0 h1 => ?_⟩
  -- a point between the end and the origin, plus the curvature
  set lam := t / toReal Δt with hlam
  have hl0 : 0 ≤ lam := div_nonneg h0 hΔt.le
  have hl1 : lam ≤ 1 := (div_le_one hΔt).mpr h1
  have h := Zonotope.add_mem_plus (Zonotope.encloseCut_outer _
    (Zonotope.point fun _ => (zero : 𝕋)) ⟨_, hP, 0, Zonotope.mem_point_zero rfl, lam, ⟨hl0, hl1⟩,
        rfl⟩)
    (Zonotope.mulVec_mem_mtimes (hFG t h0 h1).2 hu)
  have hs : I t *ᵥ u = lam • (I (toReal Δt) *ᵥ u) + (1 - lam) • (0 : Vec ℝ n)
      + (I t - lam • I (toReal Δt)) *ᵥ u := by
    rw [Matrix.sub_mulVec, smul_mulVec, smul_zero, add_zero]; abel
  rw [hs]; exact h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
