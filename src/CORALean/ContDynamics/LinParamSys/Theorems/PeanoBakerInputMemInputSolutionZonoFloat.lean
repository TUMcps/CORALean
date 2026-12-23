module

public import CORALean.ContDynamics.LinParamSys.Definitions.IsOrderAdmissibleFloat
public import CORALean.ContDynamics.LinParamSys.Operations.Canonical
public import CORALean.ContDynamics.LinParamSys.Operations.InputSolutionFloat
public import CORALean.ContDynamics.LinParamSys.Operations.InputSolutionZonoFloat
public import CORALean.ContDynamics.LinParamSys.Operations.TimeIntervalFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExistsMemCorrectionMatrixOfRemainderFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExistsPeanoBakerExpansion
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.IntervalInputRemainderFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.IntervalInputTermFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.NormSmulLeNormUpperBoundFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.PeanoBakerInputTermMem
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.PeanoBakerMemFamily
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.TaylorCoeffBoundsFloat
public import CORALean.ContDynamics.LinearSys.Operations.Canonical
public import CORALean.ContSet.ContSet.Theorems.Basic
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeMatIntervalContains
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Theorems.Convex
public import CORALean.ContSet.Zonotope.Float.Theorems.IsCompact
public import CORALean.ContSet.Zonotope.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MatPowOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MatSmulOuter

@[expose] public section

/-!
# The input's Peano–Baker terms lie in the float input solution of a matrix zonotope

`LinParamSys.inputSolutionZonoFloat`, which holds what an input adds at a constant matrix, holds it
at a matrix `Â(σ)` that varies in the matrix zonotope too. The `k`-th term is `t^{k+1}/(k+1)!` times
a point of the closed convex hull of the products `N v`, `N` in the `k`-th power of the matrix
zonotope and of its box (`MatExp.peanoBaker_mem_family`), and each float term is a zonotope,
closed and convex, with those products in it. At the end of the step the scale is that of the
float term; before it, the origin has to be an input.

## Inputs
* `sys` – system
* `Â` – time-varying matrix
* `u` – input signal
* `Δt` – step size
* `m` – Taylor order minus two
* `V` – input zonotope
* `t` – time
* `v₀` – point of the input zonotope
* `ρ` – remainder vector

## Hypotheses
* `hÂ` – matrix entries integrable
* `hÂZ` – matrix stays in the matrix zonotope
* `hu` – input integrable
* `hΔt` – step positive
* `hη` – order admissible
* `ht0` – time nonnegative
* `htr` – time at most the step
* `huV` – input values lie in the input zonotope
* `h0` – the time is the step's end, or the origin is an input
* `hv₀` – the point is an input
* `hρ` – remainder short against the point

## Conclusion
* the kept terms plus the remainder lie in the input solution
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic NormedSpace Matrix ContSet ContSetLike
open MeasureTheory Pointwise

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A smaller multiple of a point of a hull lies in a closed convex set that holds the larger
multiple of every generator, if the multiples agree or the origin is a generator. -/
private theorem aux_scaled_hull {G T : Set (Vec ℝ n)} (hcv : Convex ℝ T) (hcl : IsClosed T)
    {ct cr : ℝ} (hcr : 0 < cr) (hct : 0 ≤ ct) (hle : ct ≤ cr) (hG : ∀ z ∈ G, cr • z ∈ T)
    (h0 : ct = cr ∨ (0 : Vec ℝ n) ∈ G) {y : Vec ℝ n}
    (hy : y ∈ ct • closure (convexHull ℝ G)) : -- --- CONCL ---
    y ∈ T := by -- --- PROOF ---
  have hK : ∀ z ∈ closure (convexHull ℝ G), cr • z ∈ T := by
    have hpre : closure (convexHull ℝ G) ⊆ (fun z => cr • z) ⁻¹' T :=
      closure_minimal (convexHull_min hG (hcv.linear_preimage (cr • LinearMap.id)))
        (hcl.preimage (continuous_const_smul cr))
    exact fun z hz => hpre hz
  obtain ⟨z, hz, rfl⟩ := hy
  rcases h0 with rfl | h0
  · exact hK z hz
  -- scaled down toward the origin, the point stays in the hull
  have hz' : (ct / cr) • z ∈ closure (convexHull ℝ G) :=
    (convex_convexHull ℝ _).closure.smul_mem_of_zero_mem
      (subset_closure (subset_convexHull ℝ _ h0)) hz
      ⟨div_nonneg hct hcr.le, (div_le_one hcr).mpr hle⟩
  have h := hK _ hz'
  rwa [smul_smul, mul_div_cancel₀ _ hcr.ne'] at h

/-- The terms, each in its float term. -/
private theorem aux_terms (sys : LinParamSys 𝕄𝒵[𝕋] n) {Â : ℝ → Mat ℝ n n} {u : ℝ → Vec ℝ n}
    (hÂ : ∀ i j a b, IntervalIntegrable (fun s => Â s i j) volume a b)
    (hÂZ : ∀ s, Â s ∈ sys.A.toSet) (hu : ∀ a b, IntervalIntegrable u volume a b) {Δt : 𝕋}
    (hΔt : 0 < toReal Δt) {V : Zonotope (Vec 𝕋 n)} {t : ℝ} (ht0 : 0 ≤ t) (htr : t ≤ toReal Δt)
    (huV : ∀ s ∈ Set.Icc 0 t, u s ∈ V.toSet)
    (h0 : t = toReal Δt ∨ (0 : Vec ℝ n) ∈ V.toSet) (k : ℕ) : -- --- CONCL ---
    Real.MatExp.peanoBakerInputTerm Â u k t ∈ toSet (Mtimes.mtimes (𝕄 := 𝕄𝒵[𝕋])
        (ContSet := 𝒵[𝕋]) (sys.inputTermZonoFloat Δt k) V) ∧
      Real.MatExp.peanoBakerInputTerm Â u k t ∈ toSet (Mtimes.mtimes
        (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋])
        (MatExp.intervalInputTerm sys.A.matInterval Δt k) V) := by -- --- PROOF ---
  -- the common members of the powers of the matrix zonotope and of its box
  let 𝒞 : ℕ → Set (Mat ℝ n n) := fun k =>
    (sys.A.matPow k).toSet ∩ (Interval.matPow sys.A.matInterval k).toSet
  have hÂI : ∀ s, Â s ∈ sys.A.matInterval.toSet := fun s =>
    Zonotope.matInterval_contains _ (hÂZ s)
  have hpow : ∀ k, Â 0 ^ k ∈ 𝒞 k := fun k =>
    ⟨Zonotope.matPow_outer _ (hÂZ 0) k, Interval.matPow_outer _ (hÂI 0) k⟩
  have hstep : ∀ k s, ∀ N ∈ 𝒞 k, Â s * N ∈ 𝒞 (k + 1) := by
    rintro k s N ⟨hN, hN'⟩
    constructor
    · show Â s * N ∈ (Zonotope.matMul sys.A (sys.A.matPow k)).materialiseMat.toSet
      rw [Zonotope.materialiseMat_eq]
      exact Zonotope.matMul_outer _ _ (Set.mem_biUnion (hÂZ s) ⟨N, hN, rfl⟩)
    · show Â s * N ∈ (Interval.matMul _ (Interval.matPow _ k)).materialiseMat.toSet
      rw [Interval.materialiseMat_eq]
      exact Interval.matMul_outer _ _ (hÂI s) hN'
  -- so the term is a multiple of a point of the hull of their products
  have hmem := (Real.MatExp.peanoBaker_mem_family hÂ (𝒞 := 𝒞) (by simpa using hpow 0) hstep).2 hu
    ht0 huV k t ⟨ht0, le_rfl⟩
  have hc := MatExp.taylorCoeffBounds_mem (𝕋 := 𝕋) hΔt.le (k + 1)
  -- the scale at `t` and at the end of the step
  have hz : t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
        = toReal Δt ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ∨
      (0 : Vec ℝ n) ∈ {z | ∃ N ∈ 𝒞 k, ∃ v ∈ V.toSet, z = N *ᵥ v} :=
    h0.imp (fun h => by rw [h]) fun h => ⟨_, hpow k, 0, h, by simp⟩
  have hle : t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
      ≤ toReal Δt ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ ht0 htr _) (by positivity)
  -- the two float terms are closed, convex and hold the products
  constructor
  · refine aux_scaled_hull (Zonotope.convex_toSet _) (Zonotope.isCompact_toSet _).isClosed
      (by positivity) (by positivity) hle ?_ hz hmem
    rintro _ ⟨N, hN, v, hv, rfl⟩
    rw [← Matrix.smul_mulVec]
    refine Mtimes.mtimes_outer (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) _ V
      (Set.mem_biUnion ?_ (Set.mem_image_of_mem _ hv))
    show _ ∈ (Zonotope.matSmul _ _ (sys.A.matPow k)).materialiseMat.toSet
    rw [Zonotope.materialiseMat_eq]
    exact Zonotope.matSmul_outer hc.1 hc.2 _ hN.1
  · refine aux_scaled_hull (Zonotope.convex_toSet _) (Zonotope.isCompact_toSet _).isClosed
      (by positivity) (by positivity) hle ?_ hz hmem
    rintro _ ⟨N, hN, v, hv, rfl⟩
    rw [← Matrix.smul_mulVec]
    refine Mtimes.mtimes_outer (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) _ V
      (Set.mem_biUnion ?_ (Set.mem_image_of_mem _ hv))
    show _ ∈ (MatExp.intervalInputTerm sys.A.matInterval Δt k).toSet
    rw [MatExp.intervalInputTerm, Interval.materialiseMat_eq]
    exact Interval.smul_outer hc.1 hc.2 _ hN.2

/-- A remainder that is short against an input lies in the float remainder's product. -/
private theorem aux_remainder (sys : LinParamSys 𝕄𝒵[𝕋] n) {M₀ : Mat ℝ n n}
    (hM₀ : M₀ ∈ sys.A.toSet) {Δt : 𝕋} (hΔt : 0 < toReal Δt) {η : ℕ}
    (hη : (LinParamSys.canonical (𝕄 := ℐ[𝕋]) sys.A.matInterval).IsOrderAdmissibleFloat Δt Δt η)
    {V : Zonotope (Vec 𝕋 n)} {t : ℝ} (ht0 : 0 ≤ t) (htr : t ≤ toReal Δt) {v₀ : Vec ℝ n}
    (hv₀ : v₀ ∈ V.toSet) {ρ : Vec ℝ n} (hρ : ‖ρ‖ ≤ t * ‖v₀‖ * Real.MatExp.expRemainderBound
      (Real.Interval.smul t sys.A.matInterval.nominal).absMax η) : -- --- CONCL ---
    ρ ∈ toSet (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋])
      (MatExp.intervalInputRemainder sys.A.matInterval Δt η) V) := by -- --- PROOF ---
  set r := toReal Δt with hr
  -- a longest member of the box, and the order's condition at it
  obtain ⟨M, hM, hMn⟩ := Real.Interval.exists_norm_eq_absMax
    (Zonotope.matInterval_contains sys.A hM₀)
  have hrM := Float.MatExp.norm_smul_le_normUpperBound sys.A.matInterval Δt (M := M) hM
  have hden : (0:ℝ) < (η : ℝ) + 2 := by positivity
  have hεM : ‖r • M‖ / ((η : ℝ) + 2) < 1 :=
    lt_of_le_of_lt (le_trans (div_le_div_of_nonneg_right hrM hden.le) hη.2) (by norm_num)
  have htabs : ‖(Real.Interval.smul t sys.A.matInterval.nominal).absMax‖ ≤ ‖r • M‖ := by
    rw [Real.Interval.absMax_smul _ ht0, norm_smul, norm_smul, Real.norm_of_nonneg ht0,
      Real.norm_of_nonneg hΔt.le, hMn]
    exact mul_le_mul_of_nonneg_right htr (norm_nonneg _)
  -- the float bound is above the real one
  set Ef := MatExp.expRemainderBound
    (MatExp.normUpperBound (Interval.smul Δt Δt sys.A.matInterval)) η
  have hRf := MatExp.expRemainderBound_le η hrM ((norm_nonneg _).trans hrM) hη.2
  have hRt := Real.MatExp.expRemainderBound_mono η htabs hεM
  have hRt0 : 0 ≤ Real.MatExp.expRemainderBound
      (Real.Interval.smul t sys.A.matInterval.nominal).absMax η := by
    have h1 : 0 < 1 - ‖(Real.Interval.smul t sys.A.matInterval.nominal).absMax‖
        / ((η : ℝ) + 2) := by
      linarith [lt_of_le_of_lt (div_le_div_of_nonneg_right htabs hden.le) hεM]
    rw [Real.MatExp.expRemainderBound]; positivity
  -- the real bound at `t` under the float `E(r)`, and `r` times that under `E(r)·r`
  have hEf0 : 0 ≤ toReal Ef := hRt0.trans (hRt.trans hRf)
  have hw : r * toReal Ef ≤ toReal (mulUp Δt Ef) := mul_le_mulUp _ _
  have hρ' : ‖ρ‖ ≤ ‖v₀‖ * toReal (mulUp Δt Ef) := hρ.trans (by
    calc t * ‖v₀‖ * Real.MatExp.expRemainderBound
          (Real.Interval.smul t sys.A.matInterval.nominal).absMax η
        ≤ r * ‖v₀‖ * toReal Ef :=
          mul_le_mul (mul_le_mul_of_nonneg_right htr (norm_nonneg _)) (hRt.trans hRf) hRt0
            (mul_nonneg hΔt.le (norm_nonneg _))
      _ = ‖v₀‖ * (r * toReal Ef) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  -- a matrix that small carries `v₀` to the remainder
  obtain ⟨E, hE, hEv⟩ := Real.exists_mulVec_eq_of_norm_le
    ((mul_nonneg hΔt.le hEf0).trans hw) hρ'
  have hEm : E ∈ (MatExp.intervalInputRemainder sys.A.matInterval Δt η).toSet :=
    Interval.mem_mat_iff.mpr fun i j => by
      have h := abs_le.mp (hE i j)
      show toReal (neg _) ≤ E i j ∧ E i j ≤ toReal _
      rw [toReal_neg]
      exact h
  rw [← hEv]
  exact Mtimes.mtimes_outer (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) _ V
    (Set.mem_biUnion hEm (Set.mem_image_of_mem _ hv₀))


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.peanoBakerInput_mem_inputSolutionZonoFloat (sys : LinParamSys 𝕄𝒵[𝕋] n)
    {Â : ℝ → Mat ℝ n n} {u : ℝ → Vec ℝ n}
    (hÂ : ∀ i j a b, IntervalIntegrable (fun s => Â s i j) volume a b)
    (hÂZ : ∀ s, Â s ∈ sys.A.toSet) (hu : ∀ a b, IntervalIntegrable u volume a b) {Δt : 𝕋}
    (hΔt : 0 < toReal Δt) {m : ℕ} (hη : (LinParamSys.canonical (𝕄 := ℐ[𝕋])
      sys.A.matInterval).IsOrderAdmissibleFloat Δt Δt (m + 2))
    {V : Zonotope (Vec 𝕋 n)} {t : ℝ} (ht0 : 0 ≤ t) (htr : t ≤ toReal Δt)
    (huV : ∀ s ∈ Set.Icc 0 t, u s ∈ V.toSet) (h0 : t = toReal Δt ∨ (0 : Vec ℝ n) ∈ V.toSet)
    {v₀ : Vec ℝ n} (hv₀ : v₀ ∈ V.toSet) {ρ : Vec ℝ n}
    (hρ : ‖ρ‖ ≤ t * ‖v₀‖ * Real.MatExp.expRemainderBound
      (Real.Interval.smul t sys.A.matInterval.nominal).absMax (m + 2)) : -- --- CONCL ---
    ∑ k ∈ Finset.range (m + 2 + 1), Real.MatExp.peanoBakerInputTerm Â u k t + ρ
      ∈ (sys.inputSolutionZonoFloat Δt (m + 2) V).toSet := by -- --- PROOF ---
  have hterm := aux_terms sys hÂ hÂZ hu hΔt ht0 htr huV h0
  -- the orders from `2` on, summed as the tail recurses
  have htail : ∀ j, ∑ k ∈ Finset.range (j + 1), Real.MatExp.peanoBakerInputTerm Â u (k + 2) t
      ∈ toSet ((LinParamSys.canonical (𝕄 := ℐ[𝕋])
        sys.A.matInterval).inputTaylorSumTailFloat Δt V (j + 2)) := fun j => by
    induction j with
    | zero => rw [Finset.sum_range_one]; exact (hterm 2).2
    | succ j ih =>
      rw [Finset.sum_range_succ]
      exact Plus.plus_outer ((LinParamSys.canonical (𝕄 := ℐ[𝕋])
          sys.A.matInterval).inputTaylorSumTailFloat Δt V (j + 2))
        (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋])
          (MatExp.intervalInputTerm sys.A.matInterval Δt (j + 3)) V)
        (Set.add_mem_add ih (hterm (j + 3)).2)
  have hsplit : ∑ k ∈ Finset.range (m + 2 + 1), Real.MatExp.peanoBakerInputTerm Â u k t
      = Real.MatExp.peanoBakerInputTerm Â u 0 t + Real.MatExp.peanoBakerInputTerm Â u 1 t
        + ∑ k ∈ Finset.range (m + 1), Real.MatExp.peanoBakerInputTerm Â u (k + 2) t := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    abel
  rw [hsplit]
  -- the four parts, added up
  exact Plus.plus_outer _ (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋])
      (MatExp.intervalInputRemainder sys.A.matInterval Δt (m + 2)) V)
    (Set.add_mem_add (Plus.plus_outer _ ((LinParamSys.canonical (𝕄 := ℐ[𝕋])
        sys.A.matInterval).inputTaylorSumTailFloat Δt V (m + 2))
      (Set.add_mem_add (Plus.plus_outer
        (Mtimes.mtimes (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) (sys.inputTermZonoFloat Δt 0) V)
        (Mtimes.mtimes (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) (sys.inputTermZonoFloat Δt 1) V)
        (Set.add_mem_add (hterm 0).1 (hterm 1).1)) (htail m)))
      (aux_remainder sys (hÂZ 0) hΔt hη ht0 htr hv₀ hρ))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
