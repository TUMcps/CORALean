module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpMatZonoEnclosureFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.MatZonoCorrectionMatrixFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExistsMulVecEqOfNormLe
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpMatZonoRemainderFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.PeanoBakerMemFamily
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExistsMemCorrectionMatrixOfRemainderFloat
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeMatIntervalContains
public import CORALean.ContSet.Zonotope.Float.Theorems.Convex
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.MatPlusIntervalOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MatPowOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MatSmulOuter

@[expose] public section

/-!
# The truncated Peano–Baker series plus a short remainder, over a float matrix zonotope

`MatExp.exists_mem_intervalCorrectionMatrix_of_remainder` for a matrix `Â(σ)` that varies in a
matrix zonotope, with the two matrices of the step at a constant one: `expMatZonoEnclosure` at
`r • Z`, whose orders are taken independently, and `matZonoCorrectionMatrix`. The powers of `Z` are
a family that every `Â(σ)` maps along, so `P_k(t) x₀` is `t^k/k!` times `N_k x₀` with `N_k` in the
`k`-th power (`MatExp.peanoBaker_mem_family`); with `λ = t/r` the rest is the interpolation, whose
weights `λ^k - λ` the correction holds. At `t = r` the remainder joins the exponential instead.

## Inputs
* `Z` – float matrix zonotope
* `Â` – time-varying matrix
* `r` – float step length
* `m` – Taylor order offset
* `x₀` – start vector
* `ρ` – remainder vector

## Hypotheses
* `hÂ` – matrix entries integrable
* `hÂZ` – matrix stays in the matrix zonotope
* `hr` – step length positive
* `hεe` – order admissible for the exponential
* `hεF` – order admissible for the correction

## Conclusion
* the truncated series plus remainder is an interpolation plus a correction, and at the end of the
  step a member of the exponential alone
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix MeasureTheory NormedSpace FloatOps SoundFloatArithmetic

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Members of the powers of `Z`, one per order, that give the terms applied to `x₀`. -/
private theorem aux_members (Z : Zonotope (Mat 𝕋 n n)) {Â : ℝ → Mat ℝ n n}
    (hÂ : ∀ i j a b, IntervalIntegrable (fun s => Â s i j) volume a b)
    (hÂZ : ∀ s, Â s ∈ Z.toSet) (r : 𝕋) {t : ℝ} (ht0 : 0 ≤ t) (x₀ : Vec ℝ n) : -- --- CONCL ---
    ∃ N : ℕ → Mat ℝ n n, N 0 *ᵥ x₀ = x₀ ∧ ∀ k, N k ∈ (Z.matPow k).toSet ∧
      toReal r ^ k • N k ∈ ((Zonotope.matSmul r r Z).matPow k).toSet ∧
      Real.MatExp.peanoBakerTerm Â k t *ᵥ x₀
        = (t ^ k / (Nat.factorial k : ℝ)) • (N k *ᵥ x₀) := by -- --- PROOF ---
  -- the powers of `Z` whose scaled members are in those of `r • Z`
  let 𝒞 : ℕ → Set (Mat ℝ n n) := fun k => (Z.matPow k).toSet ∩
    (fun M => toReal r ^ k • M) ⁻¹' ((Zonotope.matSmul r r Z).matPow k).toSet
  have hrA : ∀ s, toReal r • Â s ∈ (Zonotope.matSmul r r Z).toSet := fun s =>
    Zonotope.matSmul_outer le_rfl le_rfl Z (hÂZ s)
  have h1 : (1 : Mat ℝ n n) ∈ 𝒞 0 := ⟨by simpa using Zonotope.matPow_outer Z (hÂZ 0) 0,
    by simpa using Zonotope.matPow_outer _ (hrA 0) 0⟩
  have hstep : ∀ k s, ∀ N ∈ 𝒞 k, Â s * N ∈ 𝒞 (k + 1) := by
    rintro k s N ⟨hN, hN'⟩
    have hmul : ∀ (Y : Zonotope (Mat 𝕋 n n)) {A B : Mat ℝ n n}, A ∈ Y.toSet →
        B ∈ (Y.matPow k).toSet → A * B ∈ (Y.matPow (k + 1)).toSet := fun Y A B hA hB => by
      show A * B ∈ (Zonotope.matMul Y (Y.matPow k)).materialiseMat.toSet
      rw [Zonotope.materialiseMat_eq]
      exact Zonotope.matMul_outer Y (Y.matPow k) (Set.mem_biUnion hA ⟨B, hB, rfl⟩)
    refine ⟨hmul Z (hÂZ s) hN, ?_⟩
    show toReal r ^ (k + 1) • (Â s * N) ∈ ((Zonotope.matSmul r r Z).matPow (k + 1)).toSet
    have h := hmul _ (hrA s) hN'
    rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ'] at h
  -- the sets are convex and compact, so they hold the members the theorem asks for
  have hcv : ∀ k, Convex ℝ (𝒞 k) := fun k => (Zonotope.convex_toSet _).inter
    ((Zonotope.convex_toSet _).is_linear_preimage
      ⟨fun M N => smul_add _ M N, fun a M => smul_comm _ a M⟩)
  have hcpt : ∀ k, IsCompact (𝒞 k) := fun k => (Zonotope.isCompact_toSet_mat _).inter_right
    ((Zonotope.isCompact_toSet_mat _).isClosed.preimage (continuous_const_smul _))
  have h := (Real.MatExp.peanoBaker_mem_family hÂ h1 hstep).1 hcv hcpt x₀
  choose N hN hNt using fun k => h k t ht0
  refine ⟨N, ?_, fun k => ⟨(hN k).1, (hN k).2, hNt k⟩⟩
  have h0 := hNt 0
  simpa [Real.MatExp.peanoBakerTerm] using h0.symm

/-- The scaled members add up to a member of the Taylor sum. -/
private theorem aux_taylor (Z : Zonotope (Mat 𝕋 n n)) {Q : ℕ → Mat ℝ n n}
    (hQ : ∀ k, Q k ∈ (Z.matPow k).toSet) (η : ℕ) : -- --- CONCL ---
    ∑ k ∈ Finset.range (η + 1), ((Nat.factorial k : ℝ)⁻¹) • Q k
      ∈ (MatExp.expMatZonoTaylor Z η).toSet := by -- --- PROOF ---
  have hterm : ∀ k, ((Nat.factorial k : ℝ)⁻¹) • Q k ∈ (MatExp.expMatZonoTerm Z k).toSet :=
    fun k => Zonotope.matSmul_outer (MatExp.invFactorialBounds_mem k).1
      (MatExp.invFactorialBounds_mem k).2 _ (hQ k)
  induction η with
  | zero => rw [Finset.sum_range_one]; exact hterm 0
  | succ k ih =>
    rw [Finset.sum_range_succ _ (k + 1), add_comm (∑ i ∈ Finset.range (k + 1), _)]
    show _ ∈ (Zonotope.matPlus (MatExp.expMatZonoTerm Z (k + 1))
      (MatExp.expMatZonoTaylor Z k)).materialiseMat.toSet
    rw [Zonotope.materialiseMat_eq]
    exact Zonotope.matPlus_outer _ _ (Set.add_mem_add (hterm (k + 1)) ih)

/-- Weighted members of the powers and a small matrix lie in the correction matrix. -/
private theorem aux_correction (Z : Zonotope (Mat 𝕋 n n)) {r : 𝕋} (hr : 0 < toReal r) {m : ℕ}
    {N : ℕ → Mat ℝ n n} (hN : ∀ k, N k ∈ (Z.matPow k).toSet) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) {E : Mat ℝ n n}
    (hE : ∀ i j, |E i j| ≤ toReal (MatExp.expRemainderBound
      (MatExp.normUpperBound (Interval.smul r r Z.matInterval)) (m + 2))) : -- --- CONCL ---
    ∑ i ∈ Finset.range (m + 1), ((lam ^ (i + 2) - lam) *
        (toReal r ^ (i + 2) / (Nat.factorial (i + 2) : ℝ))) • N (i + 2) + E
      ∈ (MatExp.matZonoCorrectionMatrix Z (fun i => (Z.matPow i).matInterval) r
        (m + 2)).toSet := by -- --- PROOF ---
  set Cf : ℕ → Mat ℝ n n := fun i => ((lam ^ (i + 2) - lam) *
    (toReal r ^ (i + 2) / (Nat.factorial (i + 2) : ℝ))) • N (i + 2) with hCfdef
  let T := fun i : ℕ => MatExp.matZonoCorrTerm (Z.matPow (i + 2)).matInterval r (i + 2)
  -- one order: the weight is in `[κ r^i/i!, 0]`, the member in the box of the power
  have hCf : ∀ i j k, toReal ((T i).inf j k) ≤ Cf i j k ∧
      Cf i j k ≤ toReal ((T i).sup j k) := fun i j k => by
    have hi : 2 ≤ i + 2 := by omega
    obtain ⟨-, hhi⟩ := MatExp.taylorCoeffBounds_mem hr.le (i + 2)
    set ρk := toReal r ^ (i + 2) / (Nat.factorial (i + 2) : ℝ) with hρk
    have hρ0 : 0 ≤ ρk := by positivity
    -- the coefficient's bounds
    have hκ := MatExp.corrCoeffLowTight_le (𝕋 := 𝕋) hi
    have hc := Real.MatExp.corrCoeff_le_sub hi hlam0
    have hc0 : lam ^ (i + 2) - lam ≤ 0 := sub_nonpos.mpr (pow_le_of_le_one hlam0 hlam1 (by omega))
    have hlo : toReal (mulDown (MatExp.corrCoeffLowTight (𝕋 := 𝕋) (i + 2))
        (MatExp.taylorCoeffBounds r (i + 2)).sup) ≤ (lam ^ (i + 2) - lam) * ρk :=
      le_trans (mulDown_le_mul _ _) (le_trans
        (mul_le_mul_of_nonpos_left hhi (le_trans hκ (hc.trans hc0)))
        (mul_le_mul_of_nonneg_right (hκ.trans hc) hρ0))
    have hhi' : (lam ^ (i + 2) - lam) * ρk ≤ toReal (zero : 𝕋) := by
      rw [toReal_zero]; exact mul_nonpos_of_nonpos_of_nonneg hc0 hρ0
    have hmem := Real.Interval.mem_mat_iff.mp (Interval.smul_outer hlo hhi' _
      (Zonotope.matInterval_contains _ (hN (i + 2)))) j k
    simp only [Interval.nominal, RealImage.realImage, toRealMat] at hmem
    simp only [T]
    rw [MatExp.matZonoCorrTerm, Interval.materialiseMat_eq]
    exact hmem
  -- the stored entry is the rounded sums of these, widened by the remainder's bound
  refine Real.Interval.mem_mat_iff.mpr fun j k => ?_
  set b := MatExp.expRemainderBound
    (MatExp.normUpperBound (Interval.smul r r Z.matInterval)) (m + 2)
  have hlo : toReal (sumDown fun i : Fin (m + 1) =>
        minimum ((T i).inf j k) zero)
      ≤ ∑ i ∈ Finset.range (m + 1), Cf i j k := by
    refine le_trans (sumDown_le_sum _) ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => Cf i j k)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [toReal_minimum]
    exact (min_le_left _ _).trans (hCf i j k).1
  have hhi : ∑ i ∈ Finset.range (m + 1), Cf i j k
      ≤ toReal (sumUp fun i : Fin (m + 1) =>
        maximum ((T i).sup j k) zero) := by
    refine le_trans ?_ (sum_le_sumUp _)
    rw [← Fin.sum_univ_eq_sum_range (fun i => Cf i j k)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [toReal_maximum]
    exact (hCf i j k).2.trans (le_max_left _ _)
  -- the remainder's bound on either side
  have hEjk := abs_le.mp (hE j k)
  set sLo := sumDown fun i : Fin (m + 1) =>
    minimum ((T i).inf j k) zero
  set sHi := sumUp fun i : Fin (m + 1) =>
    maximum ((T i).sup j k) zero
  simp only [MatExp.matZonoCorrectionMatrix, Interval.materialiseMat_eq, Interval.nominal,
    RealImage.realImage, toRealMat, Fin.getElem_fin, Vector.getElem_ofFn]
  show toReal (subDown sLo b) ≤ _ ∧ _ ≤ toReal (addUp sHi b)
  have hsd := subDown_le_sub sLo b
  have hau := add_le_addUp sHi b
  rw [Matrix.add_apply, Matrix.sum_apply]
  exact ⟨by linarith [hEjk.1], by linarith [hEjk.2]⟩

/-- The float remainder bound of a box holds a remainder that is short against the box. -/
private theorem aux_remainder (W : Interval (Mat 𝕋 n n)) {M₀ : Mat ℝ n n} (hM₀ : M₀ ∈ W.toSet)
    {η : ℕ} (hε : toReal (MatExp.normUpperBound W) / ((η : ℝ) + 2) ≤ 1 / 2) : -- --- CONCL ---
    0 ≤ toReal (MatExp.expRemainderBound (MatExp.normUpperBound W) η) ∧
      ∀ {B : Mat ℝ n n} (x₀ ρ : Vec ℝ n), ‖B‖ ≤ ‖W.nominal.absMax‖ →
        ‖ρ‖ ≤ ‖x₀‖ * Real.MatExp.expRemainderBound B η →
        ∃ E : Mat ℝ n n, (∀ i j, |E i j| ≤
          toReal (MatExp.expRemainderBound (MatExp.normUpperBound W) η)) ∧
            E *ᵥ x₀ = ρ := by -- --- PROOF ---
  -- a longest member of the box
  obtain ⟨M, hM, hMn⟩ := Real.Interval.exists_norm_eq_absMax hM₀
  have hrM : ‖M‖ ≤ toReal (MatExp.normUpperBound W) :=
    hMn.le.trans (MatExp.norm_absMax_le_normUpperBound W)
  have hden : (0:ℝ) < (η : ℝ) + 2 := by positivity
  have hεM : ‖M‖ / ((η : ℝ) + 2) < 1 :=
    lt_of_le_of_lt (le_trans (div_le_div_of_nonneg_right hrM hden.le) hε) (by norm_num)
  have hRf := MatExp.expRemainderBound_le η hrM ((norm_nonneg _).trans hrM) hε
  have h0 : 0 ≤ Real.MatExp.expRemainderBound M η := by
    have h1 : 0 < 1 - ‖M‖ / ((η : ℝ) + 2) := by linarith
    rw [Real.MatExp.expRemainderBound]; positivity
  refine ⟨h0.trans hRf, fun {B} x₀ ρ hB hρ => ?_⟩
  have hRt := Real.MatExp.expRemainderBound_mono η (hB.trans hMn.ge) hεM
  exact Real.exists_mulVec_eq_of_norm_le (h0.trans hRf)
    (hρ.trans (mul_le_mul_of_nonneg_left (hRt.trans hRf) (norm_nonneg _)))


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.exists_mem_expMatZonoEnclosure_of_remainder (Z : Zonotope (Mat 𝕋 n n))
    {Â : ℝ → Mat ℝ n n} (hÂ : ∀ i j a b, IntervalIntegrable (fun s => Â s i j) volume a b)
    (hÂZ : ∀ s, Â s ∈ Z.toSet) {r : 𝕋} (hr : 0 < toReal r) {m : ℕ}
    (hεe : toReal (MatExp.normUpperBound (Zonotope.matSmul r r Z).matInterval)
      / (((m + 2 : ℕ) : ℝ) + 2) ≤ 1 / 2)
    (hεF : toReal (MatExp.normUpperBound (Interval.smul r r Z.matInterval))
      / (((m + 2 : ℕ) : ℝ) + 2) ≤ 1 / 2) (x₀ ρ : Vec ℝ n) : -- --- CONCL ---
    (∀ t, 0 ≤ t → t ≤ toReal r → ‖ρ‖ ≤ ‖x₀‖ * Real.MatExp.expRemainderBound
        (Real.Interval.smul t Z.matInterval.nominal).absMax (m + 2) →
      ∃ Φ ∈ (MatExp.expMatZonoEnclosure (Zonotope.matSmul r r Z) (m + 2)).toSet,
        ∃ F ∈ (MatExp.matZonoCorrectionMatrix Z (fun i => (Z.matPow i).matInterval) r
            (m + 2)).toSet,
          ∑ k ∈ Finset.range (m + 2 + 1), Real.MatExp.peanoBakerTerm Â k t *ᵥ x₀ + ρ
            = ((1 - t / toReal r) • x₀ + (t / toReal r) • (Φ *ᵥ x₀)) + F *ᵥ x₀) ∧
    (‖ρ‖ ≤ ‖x₀‖ * Real.MatExp.expRemainderBound
        (Zonotope.matSmul r r Z).matInterval.nominal.absMax (m + 2) →
      ∃ Φ ∈ (MatExp.expMatZonoEnclosure (Zonotope.matSmul r r Z) (m + 2)).toSet,
        ∑ k ∈ Finset.range (m + 2 + 1), Real.MatExp.peanoBakerTerm Â k (toReal r) *ᵥ x₀ + ρ
          = Φ *ᵥ x₀) := by -- --- PROOF ---
  set rr := toReal r with hrr
  -- the scaled matrix is in the scaled zonotope and in the scaled box
  obtain ⟨hR0, hRe⟩ := aux_remainder _ (Zonotope.matInterval_contains _
    (Zonotope.matSmul_outer le_rfl le_rfl Z (hÂZ 0))) hεe
  obtain ⟨-, hRF⟩ := aux_remainder _ (Interval.smul_outer le_rfl le_rfl Z.matInterval
    (Zonotope.matInterval_contains Z (hÂZ 0))) hεF
  -- the terms at `t`, by members `N k` of the powers, and their part in the exponential
  have hterms : ∀ t, 0 ≤ t → t ≤ rr → ∃ N Q : ℕ → Mat ℝ n n, (∀ k, N k ∈ (Z.matPow k).toSet) ∧
      Q 0 *ᵥ x₀ = x₀ ∧ (∀ k, Q k = (rr ^ k / (Nat.factorial k : ℝ)) • N k) ∧
      (∀ E : Mat ℝ n n, (∀ i j, |E i j| ≤ toReal (MatExp.expRemainderBound
        (MatExp.normUpperBound (Zonotope.matSmul r r Z).matInterval) (m + 2))) →
        ∑ k ∈ Finset.range (m + 2 + 1), Q k + E
          ∈ (MatExp.expMatZonoEnclosure (Zonotope.matSmul r r Z) (m + 2)).toSet) ∧
      ∀ k, Real.MatExp.peanoBakerTerm Â k t *ᵥ x₀ = (t / rr) ^ k • (Q k *ᵥ x₀) := by
    intro t ht0 htr
    obtain ⟨N, hN0, hN⟩ := aux_members Z hÂ hÂZ r ht0 x₀
    refine ⟨N, fun k => (rr ^ k / (Nat.factorial k : ℝ)) • N k, fun k => (hN k).1,
      by simp [hN0], fun k => rfl, fun E hE => ?_, fun k => ?_⟩
    · have h := aux_taylor _ (fun k => (hN k).2.1) (m + 2)
      simp only [smul_smul, ← hrr, inv_mul_eq_div] at h
      exact Zonotope.matPlusInterval_outer _ _
        (Set.add_mem_add h (MatExp.mem_expMatZonoRemainder hE))
    · rw [(hN k).2.2, Matrix.smul_mulVec, smul_smul, div_pow]
      congr 1
      have : rr ^ k ≠ 0 := pow_ne_zero _ hr.ne'
      field_simp
  refine ⟨fun t ht0 htr hρ => ?_, fun hρ => ?_⟩
  · -- the interpolation, with the remainder in the correction
    obtain ⟨N, Q, hNm, hQ0, hQ, hΦ, hterm⟩ := hterms t ht0 htr
    obtain ⟨E, hE, hEv⟩ := hRF x₀ ρ (by
      obtain ⟨M, hM, hMn⟩ := Real.Interval.exists_norm_eq_absMax
        (Zonotope.matInterval_contains Z (hÂZ 0))
      refine le_trans ?_ (Real.Interval.norm_le_absMax
        (Interval.smul_outer (cLo := r) (cHi := r) le_rfl le_rfl Z.matInterval hM))
      rw [Real.Interval.absMax_smul _ ht0, norm_smul, norm_smul, Real.norm_of_nonneg ht0,
        Real.norm_of_nonneg hr.le, hMn]
      exact mul_le_mul_of_nonneg_right htr (norm_nonneg _)) hρ
    set lam := t / rr with hlam
    refine ⟨_, hΦ 0 fun i j => by simpa using hR0, _, aux_correction Z hr hNm (lam := lam)
      (div_nonneg ht0 hr.le) ((div_le_one hr).mpr htr) hE, ?_⟩
    have hsplit : ∀ f : ℕ → Vec ℝ n, ∑ k ∈ Finset.range (m + 2 + 1), f k
        = f 0 + f 1 + ∑ i ∈ Finset.range (m + 1), f (i + 2) := fun f => by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      abel
    have hC : ∀ i, ((lam ^ (i + 2) - lam) * (rr ^ (i + 2) / (Nat.factorial (i + 2) : ℝ))) •
        (N (i + 2) *ᵥ x₀) = (lam ^ (i + 2) - lam) • (Q (i + 2) *ᵥ x₀) := fun i => by
      rw [hQ, Matrix.smul_mulVec, smul_smul]
    -- order by order
    rw [Matrix.add_mulVec _ E, Matrix.sum_mulVec, hEv, add_zero, Matrix.sum_mulVec]
    simp only [hterm, Matrix.smul_mulVec, ← hrr, hC]
    rw [hsplit, hsplit]
    simp only [hQ0, pow_zero, pow_one, one_smul, sub_smul, Finset.sum_sub_distrib, smul_add,
      Finset.smul_sum]
    abel
  · -- at the end of the step the remainder is a part of the exponential
    obtain ⟨N, Q, hNm, hQ0, hQ, hΦ, hterm⟩ := hterms rr hr.le le_rfl
    obtain ⟨E, hE, hEv⟩ := hRe x₀ ρ le_rfl hρ
    refine ⟨_, hΦ E hE, ?_⟩
    rw [Matrix.add_mulVec, Matrix.sum_mulVec, hEv]
    simp only [hterm, div_self hr.ne', one_pow, one_smul]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
