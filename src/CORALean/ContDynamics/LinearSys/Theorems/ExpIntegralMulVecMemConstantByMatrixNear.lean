module

public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpIntegralSubSumMemRemainderFloat
public import CORALean.ContDynamics.LinearSys.Operations.ConstantByMatrixNear
public import CORALean.ContDynamics.LinearSys.Theorems.SumMemIntegralSumNear
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MtimesIntervalMatOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MemOfError

@[expose] public section

/-!
# The solution of a constant input by one matrix: outer enclosure

`∫₀^{Δt} e^{As} ds v` lies in `LinearSys.constantByMatrixNear` for every `v` of the constant input:
the integral is the stored sum plus the tail, both in the interval matrix, plus the distance of the
exact sum from the stored one, in the error box.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `η` – Taylor order
* `M` – matrices of the step
* `p` – constant input
* `v` – value of the input

## Hypotheses
* `hΔt` – positive step size
* `hW` – `W` bounds the exact remainder
* `hv` – value in the constant input

## Conclusion
* solution in the zonotope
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

theorem LinearSys.expIntegral_mulVec_mem_constantByMatrixNear (sys : LinearSys 𝕋 n) {Δt : 𝕋}
    {η : ℕ} (hΔt : 0 < toReal Δt) (M : LinearSys.StepMatricesNear 𝕋 n)
    (hW : ∀ j k, Real.MatExp.expRemainderMat (Scalar.toRealMat sys.A) (toReal Δt) η j k
      ≤ toReal (M.W j k)) (p : Zonotope (Vec 𝕋 n)) {v : Vec ℝ n}
      (hv : v ∈ p.toSet) : -- --- CONCL ---
    Real.MatExp.expIntegral (Scalar.toRealMat sys.A) (toReal Δt) *ᵥ v
      ∈ (sys.constantByMatrixNear Δt η M p).toSet := by -- --- PROOF ---
  have hS := sys.sum_mem_integralSumNear hΔt M.T η
  have hR := MatExp.expIntegral_sub_sum_mem_intervalInputRemainderEntrywise
      (Scalar.toRealMat sys.A) hΔt hW
  set P := ∑ i ∈ Finset.range (η + 1),
    Real.MatExp.particularCoeff (Scalar.toRealMat sys.A) (toReal Δt) i
  set Φ := Real.MatExp.expIntegral (Scalar.toRealMat sys.A) (toReal Δt)
  set S := sys.integralSumNear Δt M.T η with hSd
  have e : Φ *ᵥ v = (toRealMat S.1 + (Φ - P)) *ᵥ v + (P - toRealMat S.1) *ᵥ v := by
    rw [← Matrix.add_mulVec]; congr 1; abel
  -- the first part by the interval matrix, the second in the error box
  rw [LinearSys.constantByMatrixNear, e, ← hSd]
  simp only [Interval.materialiseMat_eq]
  refine Plus.plus_outer (S := Zonotope (Vec 𝕋 n)) _ _ (Set.add_mem_add ?_
    (show (P - toRealMat S.1) *ᵥ v ∈ Zonotope.toSet _ from Zonotope.mem_ofError
    (Interval.mtimesIntervalMat_outer _ _ (Set.mem_biUnion (x := P - toRealMat S.1) ?_
      ⟨v, Zonotope.interval_contains p hv, rfl⟩))))
  · refine Mtimes.mtimes_outer (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) _ p
      (Set.mem_biUnion (x := toRealMat S.1 + (Φ - P)) ?_ ⟨v, hv, rfl⟩)
    refine Interval.mem_mat_iff.2 fun i j => ?_
    -- the tail widens the stored sum by the remainder
    obtain ⟨h1, h2⟩ := Interval.mem_mat_iff.1 hR i j
    simp only [MatExp.intervalInputRemainderEntrywise] at h1 h2
    have a1 := addDown_le_add (S.1 i j) (neg (mulUp Δt (M.W i j)))
    have a3 := add_le_addUp (S.1 i j) (mulUp Δt (M.W i j))
    simp only [Matrix.add_apply, toRealMat, Matrix.sub_apply] at *
    constructor <;> linarith
  · refine Interval.mem_mat_iff.2 fun i j => ?_
    obtain ⟨h1, h2⟩ := Interval.mem_mat_iff.1 hS i j
    have := subDown_le_sub (S.2.inf i j) (S.1 i j)
    have := sub_le_subUp (S.2.sup i j) (S.1 i j)
    simp only [Matrix.sub_apply, toRealMat]
    constructor <;> linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
