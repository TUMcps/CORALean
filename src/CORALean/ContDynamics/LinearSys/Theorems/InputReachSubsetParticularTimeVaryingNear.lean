module

public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.IntervalInputTermFloat
public import CORALean.ContDynamics.LinearSys.Operations.ParticularTimeVaryingNear
public import CORALean.ContDynamics.LinearSys.Theorems.InputReachSubsetInputSolutionEntrywise
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesNearOuter

@[expose] public section

/-!
# The solution of a time-varying input: outer enclosure

Everything the input alone reaches within the step lies in `LinearSys.particularTimeVaryingNear`:
the exact terms lie in the images under the stored ones, the tail in the image under the remainder.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `η` – Taylor order
* `M` – matrices of the step
* `V` – input set

## Hypotheses
* `hΔt` – positive step size
* `hW` – `W` bounds the exact remainder

## Conclusion
* reachable set of the input in the zonotope
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike Pointwise Matrix
open NormedSpace (exp)
open scoped CORALean.Real

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The Minkowski sum of plain sets. -/
@[reducible] private def aux_setPlus (k : ℕ) : Plus (Set (Vec ℝ k)) (Vec ℝ k) :=
  ⟨fun a b => a + b, fun _ _ => le_rfl⟩

/-- The image of a plain set under a matrix. -/
@[reducible] private def aux_setMtimes : Mtimes (Mat ℝ) ExactSet where
  mtimes M s := (M *ᵥ ·) '' s
  mtimes_outer M s := by
    simp only [ContSet.toSet_mat, Scalar.toRealMat_real, Set.biUnion_singleton]
    exact le_rfl

/-- The closed convex hull of the images under an interval matrix; not computable since a hull of
real sets is not. -/
@[reducible] private noncomputable def aux_setMtimesInterval :
    Mtimes ℐ ExactSet where
  mtimes I s := closure (convexHull ℝ (⋃ A ∈ toSet I, (A *ᵥ ·) '' s))
  mtimes_outer _ _ := (subset_convexHull ℝ _).trans subset_closure

attribute [local instance] aux_setPlus aux_setMtimes aux_setMtimesInterval


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.inputReach_subset_particularTimeVaryingNear (sys : LinearSys 𝕋 n) {Δt : 𝕋}
    {η : ℕ} (hΔt : 0 < toReal Δt) (M : LinearSys.StepMatricesNear 𝕋 n)
    (hW : ∀ j k, Real.MatExp.expRemainderMat (Scalar.toRealMat sys.A) (toReal Δt) η j k
      ≤ toReal (M.W j k)) (V : Zonotope (Vec 𝕋 n)) : -- --- CONCL ---
    sys.inputReach (S := 𝒵[𝕋]) V (toReal Δt)
      ⊆ (sys.particularTimeVaryingNear Δt η M V).toSet := by -- --- PROOF ---
  -- each exact term lies in the image under the stored one
  have hterm : ∀ i, (sys.inputTerm (toReal Δt) i *ᵥ ·) '' V.toSet
      ⊆ (Zonotope.mtimesNear (M.T i)
        (MatExp.intervalInputTerm (Interval.point sys.A) Δt i) V).toSet := by
    rintro i _ ⟨x, hx, rfl⟩
    exact Zonotope.mtimesNear_outer _
      (MatExp.smul_pow_mem_intervalInputTerm _ hΔt.le (Interval.mem_point sys.A) i) hx
  have hsum : ∀ i, toSet (sys.inputTaylorSum (S := ExactSet) (toReal Δt) V.toSet i)
      ⊆ (LinearSys.step_seriesSum sys Δt M.T V i).toSet := by
    intro i
    induction i with
    | zero => exact hterm 0
    | succ i ih =>
      rw [LinearSys.step_seriesSum, Zonotope.materialise_eq]
      exact (Set.add_subset_add ih (hterm (i + 1))).trans (Zonotope.plus_outer _ _)
  -- the closed convex remainder lies in the float one
  have hrem : toSet (Mtimes.mtimes (𝕄 := ℐ) (ContSet := ExactSet)
      (Real.MatExp.inputRemainderEntrywise (Scalar.toRealMat sys.A) (toReal Δt) η)
      (V.toSet : Set (Vec ℝ n)))
      ⊆ toSet (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋])
        (MatExp.intervalInputRemainderEntrywise Δt M.W) V) := by
    set Z := Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋])
      (MatExp.intervalInputRemainderEntrywise Δt M.W) V
    refine closure_minimal (convexHull_min ?_ (ConvexSet.convex_toSet Z))
      (CompactSet.isClosed_toSet Z)
    refine Set.iUnion₂_subset fun B hB => ?_
    -- a member of the exact box is in the float one, entry by entry
    have hBf : B ∈ (MatExp.intervalInputRemainderEntrywise Δt M.W).toSet := by
      refine Interval.mem_mat_iff.mpr fun j k => ?_
      obtain ⟨h1, h2⟩ := Real.Interval.mem_mat_iff.mp hB j k
      have hmul := mul_le_mulUp Δt (M.W j k)
      have hmul' := le_trans (mul_le_mul_of_nonneg_left (hW j k) hΔt.le) hmul
      simp only [Real.MatExp.inputRemainderEntrywise] at h1 h2
      simp only [MatExp.intervalInputRemainderEntrywise, toReal_neg]
      constructor <;> linarith
    exact (Set.subset_biUnion_of_mem (u := fun A => (A *ᵥ ·) '' V.toSet) hBf).trans
      (Mtimes.mtimes_outer (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋])
        (MatExp.intervalInputRemainderEntrywise Δt M.W) V)
  -- the exact set is the series plus the remainder
  have hexact := sys.inputReach_subset_inputSolutionEntrywise (S := ExactSet) hΔt η
    (U := V.toSet) (ConvexSet.convex_toSet V) (CompactSet.isClosed_toSet V)
    (CompactSet.isBounded_toSet V) (convex_convexHull ℝ _).closure isClosed_closure
    ((CompactSet.isBounded_toSet _).subset hrem)
  refine hexact.trans ?_
  unfold LinearSys.particularTimeVaryingNear LinearSys.inputSolutionEntrywise
  exact (Set.add_subset_add (hsum η) hrem).trans
    (Plus.plus_outer (LinearSys.step_seriesSum sys Δt M.T V η) _)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
