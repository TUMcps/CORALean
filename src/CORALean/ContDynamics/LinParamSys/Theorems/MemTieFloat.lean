module

public import CORALean.ContDynamics.LinParamSys.Operations.TieFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.ExistsSeriesPowerSets
public import CORALean.ContDynamics.LinParamSys.Theorems.MemSeriesPower
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.PeanoBakerMemProducts
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.PeanoBakerTsumEq
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExistsMulVecEqOfAbsLe
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.CorrCoeffBound
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.CorrCoeffLowTightFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.InvFactorialBoundsFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExponentialRemainder
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Real.Theorems.NormLeAbsMax

@[expose] public section

/-!
# A run of a parametric system lies in the mappings with the correction of `tieFloat`

A run of `x' = A(t) x` over a step `r`, for any integrable `A(t)` whose products of `k` values times
`r` lie in the `k`-th power of the series, at constant and at varying parameters alike. At a time
`t` of the step there are `N_k` in the `k`-th power and `M` in `LinParamSys.tieFloat` with
`x t = x 0 + (t/r) Σ N_k x 0/k! + M x 0`: the chord to a point of the mapping, then the correction.

## Inputs
* `zonoPowers` – powers as matrix zonotopes
* `intPowers` – powers as interval matrices
* `rem` – remainder of the series
* `r` – step
* `A` – matrix signal
* `x` – run

## Hypotheses
* `hr` – step positive
* `hA` – matrix entries integrable
* `hZ` – the zonotope powers hold the products
* `hI` – the interval powers hold the products
* `hrem` – remainder holds the exact box of a set of `r A`
* `hxc` – run continuous
* `hx` – run solves the integral equation

## Conclusion
* the state as the chord plus the correction
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic NormedSpace Matrix ContSet ContSetLike
open MeasureTheory

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.mem_tieFloat {zonoPowers : List (Zonotope (Mat 𝕋 n n))}
    {intPowers : List (Interval (Mat 𝕋 n n))} {rem : Interval (Mat 𝕋 n n)} {r : ℝ} (hr : 0 < r)
    {A : ℝ → Mat ℝ n n} (hA : ∀ i j a b, IntervalIntegrable (fun s => A s i j) volume a b)
    (hZ : ∀ (k : ℕ) (hk : k < zonoPowers.length) (s : List ℝ), s.length = k + 1 →
      (s.map fun σ => r • A σ).prod ∈ zonoPowers[k].toSet)
    (hI : ∀ (k : ℕ) (hk : k < intPowers.length) (s : List ℝ),
      s.length = zonoPowers.length + k + 1 → (s.map fun σ => r • A σ).prod ∈ intPowers[k].toSet)
    (hrem : ∃ X : CORALean.Real.Interval (Mat ℝ n n), (∀ s, r • A s ∈ X.toSet)
      ∧ (CORALean.Real.MatExp.exponentialRemainder X
          (zonoPowers.length + intPowers.length)).toSet ⊆ rem.toSet)
    {x : ℝ → Vec ℝ n} (hxc : ContinuousOn x (Set.Icc 0 r))
    (hx : ∀ s ∈ Set.Icc 0 r, x s = x 0 + ∫ σ in (0:ℝ)..s, A σ *ᵥ x σ) : -- --- CONCL ---
    ∀ t ∈ Set.Icc 0 r, ∃ N : ℕ → Mat ℝ n n,
      (∀ (k : ℕ) (hk : k < zonoPowers.length), N (k + 1) ∈ zonoPowers[k].toSet) ∧
      (∀ (k : ℕ) (hk : k < intPowers.length),
        N (zonoPowers.length + k + 1) ∈ intPowers[k].toSet) ∧
      ∃ M ∈ (LinParamSys.tieFloat zonoPowers intPowers rem).toSet,
        x t = x 0 + (t / r) • (∑ k ∈ Finset.range (zonoPowers.length + intPowers.length),
            ((Nat.factorial (k + 1) : ℝ))⁻¹ • (N (k + 1) *ᵥ x 0))
          + M *ᵥ x 0 := by -- --- PROOF ---
  intro t ht
  set η := zonoPowers.length + intPowers.length with hηdef
  obtain ⟨X, hX, hXrem⟩ := hrem
  set Bm : Mat ℝ n n := X.absMax with hBm
  set W : Mat ℝ n n := exp Bm - CORALean.Real.MatExp.expTaylor Bm η with hW
  set Bs : Mat ℝ n n := r⁻¹ • Bm with hBs
  have hAB : ∀ s i j, |A s i j| ≤ Bs i j := fun s i j => by
    have h := CORALean.Real.Interval.mem_mat_iff.mp (hX s) i j
    have h' : |r * A s i j| ≤ Bm i j := abs_le_max_abs_abs h.1 h.2
    rw [abs_mul, abs_of_pos hr] at h'
    show |A s i j| ≤ r⁻¹ * Bm i j
    rw [inv_mul_eq_div, le_div_iff₀ hr, mul_comm]
    exact h'
  have hBm0 : ∀ i j, 0 ≤ Bm i j := fun i j => le_max_of_le_left (abs_nonneg _)
  have hrem : ∀ N : Mat ℝ n n, (∀ i j, |N i j| ≤ W i j) → N ∈ rem.toSet := fun N hN => by
    refine hXrem (CORALean.Real.Interval.mem_mat_iff.mpr fun i j => ?_)
    have h := abs_le.mp (hN i j)
    show (0 : Mat ℝ n n) i j - W i j ≤ N i j ∧ N i j ≤ (0 : Mat ℝ n n) i j + W i j
    rw [Matrix.zero_apply, zero_sub, zero_add]
    exact h
  -- 1. the run is the series of the terms applied to `x 0`
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 r := Set.Icc_subset_Icc le_rfl ht.2
  set Ab : CORALean.Real.Interval (Mat ℝ n n) := ⟨-Bs, Bs⟩ with hAbdef
  have hAb : ∀ s, A s ∈ Ab.toSet := fun s =>
    CORALean.Real.Interval.mem_mat_iff.mpr fun i j => abs_le.mp (hAB s i j)
  have h := (CORALean.Real.MatExp.peanoBaker_tsum_eq hA hAb (u := fun _ => 0)
    (fun _ _ => intervalIntegrable_const) ht.1 (hxc.mono hsub)
    (fun s hs => by simpa only [add_zero] using hx s (hsub hs)) (ν := 0)
    (fun _ _ => by rw [norm_zero])).2.2
  have hzero : ∀ k s, CORALean.Real.MatExp.peanoBakerInputTerm A (fun _ => 0) k s = 0 := by
    intro k
    induction k with
    | zero => exact fun s => intervalIntegral.integral_zero
    | succ k ih =>
      intro s
      simp only [CORALean.Real.MatExp.peanoBakerInputTerm, ih, Matrix.mulVec_zero,
        intervalIntegral.integral_zero]
  simp only [hzero, tsum_zero, add_zero] at h
  -- 2. its tail past the order `η` is a matrix of the remainder applied to `x 0`
  set f : ℕ → Vec ℝ n := fun k => CORALean.Real.MatExp.peanoBakerTerm A k t *ᵥ x 0 with hf
  have hfb : ∀ k i, |f k i| ≤ (((Nat.factorial k : ℝ)⁻¹ • Bm ^ k) *ᵥ fun j => |x 0 j|) i := by
    intro k i
    refine ((CORALean.Real.MatExp.abs_peanoBakerTerm_mulVec_le hA hAB).1 (x 0) k t ht.1 i).trans ?_
    have hP : 0 ≤ (Bm ^ k *ᵥ fun j => |x 0 j|) i := by
      show 0 ≤ ∑ j, (Bm ^ k) i j * |x 0 j|
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (Matrix.pow_apply_nonneg hBm0 k i j) (abs_nonneg _)
    have hfac : t ^ k / (Nat.factorial k : ℝ) * (r⁻¹) ^ k ≤ (Nat.factorial k : ℝ)⁻¹ := by
      have h1 : t ^ k * (r⁻¹) ^ k ≤ 1 := by
        refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 _)
          (pow_nonneg (inv_nonneg.mpr hr.le) _)).trans_eq ?_
        rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
      rw [div_mul_eq_mul_div, inv_eq_one_div (Nat.factorial k : ℝ)]
      exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg (Nat.factorial k))
    rw [hBs, smul_pow, Matrix.smul_mulVec, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hfac hP
  -- the tail of the terms is within `W |x 0|`
  have htail := CORALean.Real.MatExp.abs_tsum_le_exp_sub_expTaylor Bm (fun j => |x 0 j|) hfb η
  have hW0 : ∀ i j, 0 ≤ W i j := fun i j => by
    have h' := (CORALean.Real.MatExp.abs_tsum_le_exp_sub_expTaylor Bm (Pi.single j 1)
      (f := fun _ => 0) (fun k i => by
        rw [Pi.zero_apply, abs_zero, Matrix.mulVec_single_one]
        exact mul_nonneg (by positivity) (Matrix.pow_apply_nonneg hBm0 k i j)) η).2 i
    rw [tsum_zero, Pi.zero_apply, abs_zero, Matrix.mulVec_single_one] at h'
    exact h'
  obtain ⟨E, hE, hEx⟩ := CORALean.Real.exists_mulVec_eq_of_abs_le hW0 htail.2
  -- 3. the kept terms, `θ^k/k!` times a product of the power's set
  obtain ⟨Pow, hPowcl, hPow0, hPowZ, hPowI, hPowmem⟩ :=
    LinParamSys.exists_seriesPowerSets zonoPowers intPowers
  set θ := t / r with hθdef
  have hθ0 : 0 ≤ θ := div_nonneg ht.1 hr.le
  have hθ1 : θ ≤ 1 := (div_le_one hr).mpr ht.2
  have hnorm : ∀ s, ‖A s‖ ≤ ‖Ab.absMax‖ := fun s => CORALean.Real.Interval.norm_le_absMax (hAb s)
  -- each term is a product of the set of its power
  have hk : ∀ k, ∃ N : Mat ℝ n n, k ≤ η → N ∈ Pow k ∧
      f k = (θ ^ k * ((Nat.factorial k : ℝ))⁻¹) • (N *ᵥ x 0) := by
    intro k
    by_cases hkη : k ≤ η
    swap
    · exact ⟨0, fun h => absurd h hkη⟩
    have hprod : ∀ s : List ℝ, s.length = k → (s.map fun σ => r • A σ).prod ∈ Pow k := by
      intro s hs
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, List.length_eq_zero_iff] at hs
        rw [hs, h0, hPow0]
        rfl
      · exact hPowmem (fun σ => r • A σ) hZ hI k h0 hkη s hs
    -- the family of the products, times `r^k`
    obtain ⟨N, hN, hNe⟩ := (CORALean.Real.MatExp.peanoBaker_mem_products hA hnorm hr
      (hPowcl k).1 (hPowcl k).2 k hprod).1 (x 0) t ht.1
    refine ⟨N, fun _ => ⟨hN, ?_⟩⟩
    show CORALean.Real.MatExp.peanoBakerTerm A k t *ᵥ x 0 = _
    rw [hNe, hθdef, div_pow]
    congr 1
    have := hr.ne'
    field_simp
  choose N hN using hk
  have hmem : ∀ k, 1 ≤ k → k ≤ η →
      N k ∈ (LinParamSys.seriesPower zonoPowers intPowers k).toSet := fun k h1 h2 =>
    LinParamSys.mem_seriesPower hPowZ hPowI h1 h2 (hN k h2).1
  -- 4. the correction `M`: the orders `2 … η` in their boxes, zero past the series, and the tail
  set term : ℕ → Interval (Mat 𝕋 n n) := fun i =>
    (Interval.smul (MatExp.invFactorialBounds i).inf (MatExp.invFactorialBounds i).sup
      (Interval.smul (MatExp.corrCoeffLowTight i) FloatOps.zero
        (LinParamSys.seriesPower zonoPowers intPowers i))).materialiseMat with hterm
  set m : ℕ → Mat ℝ n n := fun j => ((Nat.factorial (j + 2) : ℝ))⁻¹ •
    ((if j + 2 ≤ η then θ ^ (j + 2) - θ else 0) •
      (if j + 2 ≤ η then N (j + 2) else 0)) with hm
  have hmterm : ∀ j, j + 2 ≤ η → m j ∈ (term (j + 2)).toSet := by
    intro j hj
    have hlow : toReal (MatExp.corrCoeffLowTight (𝕋 := 𝕋) (j + 2))
        ≤ CORALean.Real.MatExp.corrCoeff (j + 2) := MatExp.corrCoeffLowTight_le (by omega)
    have hc1 : toReal (MatExp.corrCoeffLowTight (𝕋 := 𝕋) (j + 2)) ≤ θ ^ (j + 2) - θ :=
      hlow.trans (CORALean.Real.MatExp.corrCoeff_le_sub (by omega) hθ0)
    have hc2 : θ ^ (j + 2) - θ ≤ toReal (FloatOps.zero : 𝕋) := by
      rw [toReal_zero, sub_nonpos, pow_succ]
      exact mul_le_of_le_one_left hθ0 (pow_le_one₀ hθ0 hθ1)
    -- the two boxes, scalar by scalar
    have hw := MatExp.invFactorialBounds_mem (𝕋 := 𝕋) (j + 2)
    simp only [hterm, hm, if_pos hj]
    rw [Interval.materialiseMat_eq]
    exact Interval.smul_outer hw.1 hw.2 _
      (Interval.smul_outer hc1 hc2 _ (hmem (j + 2) (by omega) hj))
  -- at `η = 1` the box of order `2` holds `0`
  have hm0 : ∀ j, ¬ j + 2 ≤ η → m j = 0 := fun j hj => by
    simp only [hm, if_neg hj, smul_zero]
  have h2 : (0 : Mat ℝ n n) ∈ (term 2).toSet ∨ 2 ≤ η := by
    by_cases h : 2 ≤ η
    · exact Or.inr h
    left
    have hlo : toReal (MatExp.corrCoeffLowTight (𝕋 := 𝕋) 2) ≤ 0 := by
      have h0 := (MatExp.corrCoeffLowTight_le (𝕋 := 𝕋) (le_refl 2)).trans
        (CORALean.Real.MatExp.corrCoeff_le_sub (le_refl 2) le_rfl)
      rwa [zero_pow two_ne_zero, sub_zero] at h0
    have h0P : (0 : Mat ℝ n n) ∈ (LinParamSys.seriesPower zonoPowers intPowers 2).toSet := by
      have hlen : η < 2 := by omega
      unfold LinParamSys.seriesPower
      rw [if_neg (by omega), List.getD, List.getElem?_eq_none (by omega), Option.getD_none]
      refine CORALean.Real.Interval.mem_mat_iff.mpr fun _ _ => ?_
      show toReal FloatOps.zero ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ toReal FloatOps.zero
      simp [toReal_zero]
    -- so `0` is in the box of order `2`
    have hw := MatExp.invFactorialBounds_mem (𝕋 := 𝕋) 2
    have h1 := Interval.smul_outer hw.1 hw.2 _ (Interval.smul_outer (c := 0) hlo
      (by rw [toReal_zero]) _ h0P)
    rw [zero_smul, smul_zero] at h1
    simp only [hterm]
    rw [Interval.materialiseMat_eq]
    exact h1
  have hfirst : m 0 ∈ (term 2).toSet := by
    by_cases h : 2 ≤ η
    · exact hmterm 0 h
    · rw [hm0 0 (by omega)]
      exact h2.resolve_right h
  -- the fold holds the sum of the orders
  have hfold : ∀ j, j = 0 ∨ j + 2 ≤ η → ∑ i ∈ Finset.range (j + 1), m i
      ∈ ((List.range j).foldl (fun sum k => (Interval.matPlus sum (term (k + 3))).materialiseMat)
        (term 2)).toSet := by
    intro j
    induction j with
    | zero => intro _; rw [Finset.sum_range_one]; exact hfirst
    | succ j ih =>
      intro h
      have h' : j + 1 + 2 ≤ η := h.resolve_left (Nat.succ_ne_zero _)
      rw [Finset.sum_range_succ, List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [Interval.materialiseMat_eq]
      exact Interval.matPlus_outer _ _ (ih (Or.inr (by omega))) (hmterm (j + 1) h')
  set Mt := ∑ i ∈ Finset.range (η - 2 + 1), m i with hMt
  have hM : Mt + E ∈ (LinParamSys.tieFloat zonoPowers intPowers rem).toSet := by
    unfold LinParamSys.tieFloat
    rw [Interval.materialiseMat_eq]
    exact Interval.matPlus_outer _ _ (hfold (η - 2) (by omega)) (hrem E hE)
  -- 5. the identity: `θ^k = θ + (θ^k - θ)`, and the first order has no curvature
  set g : ℕ → Vec ℝ n := fun k => ((Nat.factorial k : ℝ))⁻¹ • (N k *ᵥ x 0) with hg
  -- the orders from `2` on; the first has `θ - θ = 0`
  have hMtv : Mt *ᵥ x 0 = ∑ k ∈ Finset.range η, (θ ^ (k + 1) - θ) • g (k + 1) := by
    have hmv : ∀ i, i + 2 ≤ η → m i *ᵥ x 0 = (θ ^ (i + 2) - θ) • g (i + 2) := fun i hi => by
      simp only [hm, hg, if_pos hi, Matrix.smul_mulVec, smul_smul]
      rw [mul_comm]
    rw [hMt, Matrix.sum_mulVec]
    rcases Nat.lt_or_ge η 2 with h | h
    · rw [show η - 2 + 1 = 1 by omega, Finset.sum_range_one, hm0 0 (by omega),
        Matrix.zero_mulVec]
      refine (Finset.sum_eq_zero fun k hk => ?_).symm
      have : k = 0 := by have := Finset.mem_range.mp hk; omega
      rw [this, zero_add, pow_one, sub_self, zero_smul]
    · conv_rhs => rw [show η = η - 1 + 1 by omega, Finset.sum_range_succ']
      simp only [zero_add, pow_one, sub_self, zero_smul, add_zero]
      rw [show η - 2 + 1 = η - 1 by omega]
      exact Finset.sum_congr rfl fun i hi => hmv i (by
        have := Finset.mem_range.mp hi; omega)
  -- the kept terms: the state and the chord
  have hkept : ∑ k ∈ Finset.range (η + 1), f k
      = x 0 + ∑ k ∈ Finset.range η, θ ^ (k + 1) • g (k + 1) := by
    have h0 : f 0 = x 0 := by
      show (1 : Mat ℝ n n) *ᵥ x 0 = x 0
      exact Matrix.one_mulVec _
    rw [Finset.sum_range_succ', h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [(hN (k + 1) (by omega)).2, hg, smul_smul]
  refine ⟨N, fun k hk => ?_, fun k hk => ?_, Mt + E, hM, ?_⟩
  · have h := (hN (k + 1) (by omega)).1
    rwa [hPowZ k hk] at h
  · have h := (hN (zonoPowers.length + k + 1) (by omega)).1
    rwa [hPowI k hk] at h
  · have hsum : Summable f :=
      (CORALean.Real.MatExp.abs_tsum_le_exp_sub_expTaylor Bm (fun j => |x 0 j|) hfb η).1
    -- the chord takes `θ` of the sum, the correction the rest
    have hsplit : ∑ k ∈ Finset.range η, (θ ^ (k + 1) - θ) • g (k + 1)
        = ∑ k ∈ Finset.range η, θ ^ (k + 1) • g (k + 1)
          - θ • ∑ k ∈ Finset.range η, g (k + 1) := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => sub_smul _ _ _
    rw [h, ← hsum.sum_add_tsum_nat_add (η + 1), ← hEx, hkept, Matrix.add_mulVec, hMtv, hsplit]
    show _ = x 0 + θ • ∑ k ∈ Finset.range η, g (k + 1) + _
    abel

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
