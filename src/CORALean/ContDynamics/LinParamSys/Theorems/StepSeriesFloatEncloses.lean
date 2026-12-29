module

public import CORALean.ContDynamics.LinParamSys.Definitions.StepSeriesEncloses
public import CORALean.ContDynamics.LinParamSys.Operations.StepSeriesFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.DependentTermsZonoFloatOuter
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpIntervalMixedRestFloatMem
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpmOneParamFloatOuter
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.InvFactorialBoundsFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.PowMemOneParamPowerZonotopes
public import CORALean.ContDynamics.LinearSys.Theorems.ExponentialRemainderFloatSubset
public import CORALean.ContSet.Zonotope.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MatSmulOuter

@[expose] public section

/-!
# The computed series encloses the exponential of every member

At one matrix over the step the products of its values are its powers, so the square may be taken in
the parameters at once. With `M` a member and `P = r M`, the terms up to the second order lie in the
dependent sum, those of the orders `3, …, k` in the scaled powers, and what is past them in the
interval part.

## Inputs
* `A` – matrix zonotope
* `r` – step
* `k` – intermediate order
* `η` – Taylor order

## Hypotheses
* none

## Conclusion
* the step is positive, and the series encloses the exponential of `r M` for every member `M`
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic NormedSpace
open scoped Pointwise

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A power from the one before. -/
private theorem aux_next {rA Q : Zonotope (Mat 𝕋 n n)} {P : Mat ℝ n n} (hP : P ∈ rA.toSet) {i : ℕ}
    (hQ : P ^ i ∈ Q.toSet) : P ^ (i + 1) ∈ (Zonotope.matMul Q rA).materialiseMat.toSet := by
  rw [Zonotope.materialiseMat_eq, pow_succ]
  refine Zonotope.matMul_outer _ _ ?_
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
  exact ⟨_, hQ, _, hP, rfl⟩

/-- The listed powers hold the powers. -/
private theorem aux_powers {rA : Zonotope (Mat 𝕋 n n)} {P : Mat ℝ n n}
    (hP : P ∈ rA.toSet) : -- --- CONCL ---
    ∀ (j i : ℕ) (Q : Zonotope (Mat 𝕋 n n)), P ^ i ∈ Q.toSet →
      (LinParamSys.step_seriesPowers rA j Q).length = j ∧
        ∀ (l : ℕ) (hl : l < (LinParamSys.step_seriesPowers rA j Q).length),
          P ^ (i + l) ∈ (LinParamSys.step_seriesPowers rA j Q)[l].toSet := by -- --- PROOF ---
  intro j
  induction j with
  | zero => exact fun i Q _ => ⟨rfl, fun l hl => absurd hl (Nat.not_lt_zero l)⟩
  | succ j ih =>
    intro i Q hQ
    obtain ⟨hlen, hmem⟩ := ih (i + 1) _ (aux_next hP hQ)
    refine ⟨by simp only [LinParamSys.step_seriesPowers, List.length_cons, hlen], fun l hl => ?_⟩
    cases l with
    | zero => exact hQ
    | succ l =>
      have h := hmem l (by simpa only [LinParamSys.step_seriesPowers, List.length_cons,
        Nat.add_lt_add_iff_right] using hl)
      rwa [show i + 1 + l = i + (l + 1) by omega] at h

/-- The sum with the terms of a list of powers. -/
private theorem aux_sum {P : Mat ℝ n n} : -- --- CONCL ---
    ∀ (Ps : List (Zonotope (Mat 𝕋 n n))) (i : ℕ)
    (S : Zonotope (Mat 𝕋 n n)) (X : Mat ℝ n n), X ∈ S.toSet →
      (∀ (l : ℕ) (hl : l < Ps.length), P ^ (i + l) ∈ Ps[l].toSet) →
        X + ∑ l ∈ Finset.range Ps.length, ((Nat.factorial (i + l) : ℝ)⁻¹) • P ^ (i + l)
          ∈ (LinParamSys.step_seriesSum i S Ps).toSet := by -- --- PROOF ---
  intro Ps
  induction Ps with
  | nil => intro i S X hX _; simpa [LinParamSys.step_seriesSum] using hX
  | cons Q Ps ih =>
    intro i S X hX hPs
    have h0 : P ^ i ∈ Q.toSet := hPs 0 (Nat.succ_pos _)
    have hw := MatExp.invFactorialBounds_mem (𝕋 := 𝕋) i
    have h := ih (i + 1) (Zonotope.matPlus S (Zonotope.matSmul (MatExp.invFactorialBounds i).inf
      (MatExp.invFactorialBounds i).sup Q)).materialiseMat (X + ((Nat.factorial i : ℝ)⁻¹) • P ^ i)
      (by
        rw [Zonotope.materialiseMat_eq]
        exact Zonotope.matPlus_outer S _ (Set.add_mem_add hX
          (Zonotope.matSmul_outer hw.1 hw.2 Q h0)))
      (fun l hl => by
        have h := hPs (l + 1) (Nat.succ_lt_succ hl)
        rwa [show i + (l + 1) = i + 1 + l by omega] at h)
    rw [List.length_cons, Finset.sum_range_succ', add_comm (∑ _ ∈ _, _), ← add_assoc]
    rw [Nat.add_zero, Finset.sum_congr rfl fun l _ => by
      rw [show i + (l + 1) = i + 1 + l by omega]]
    exact h

/-- The last power, by iteration. -/
private theorem aux_last {rA : Zonotope (Mat 𝕋 n n)} {P : Mat ℝ n n} (hP : P ∈ rA.toSet)
    {Q : Zonotope (Mat 𝕋 n n)} {i : ℕ} (hQ : P ^ i ∈ Q.toSet) : -- --- CONCL ---
    ∀ j : ℕ, P ^ (i + j)
      ∈ ((fun R => (Zonotope.matMul R rA).materialiseMat)^[j] Q).toSet := by -- --- PROOF ---
  intro j
  induction j with
  | zero => simpa using hQ
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← Nat.add_assoc]
    exact aux_next hP ih

/-- The series of one parameter encloses. -/
private theorem aux_one {A : Zonotope (Mat 𝕋 n n)} {r : 𝕋} (hr : 0 < toReal r) {η : ℕ}
    (hη : 2 ≤ η) (h1 : A.h = 1) {M : Mat ℝ n n} (hM : M ∈ A.toSet) : -- --- CONCL ---
    ∀ S ∈ LinParamSys.step_seriesOne A r η, S.Encloses (toReal r • M) := by -- --- PROOF ---
  intro S hS
  simp only [LinParamSys.step_seriesOne, Option.mem_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hS
  obtain ⟨E, hE, rem, hrem, rfl⟩ := hS
  have hlen : (MatExp.oneParamPowerZonotopes A r η).length = η := by
    rw [MatExp.oneParamPowerZonotopes, dif_pos h1, List.length_ofFn]
  refine ⟨?_, fun k hk => MatExp.pow_mem_oneParamPowerZonotopes A h1 hr.le hk hM,
    fun k hk => absurd hk (Nat.not_lt_zero k), by simpa [hlen] using hη, ?_⟩
  · -- the exponential, its box apart
    obtain ⟨a, ha, e, he, hsum⟩ := MatExp.exp_mem_expmOneParam A hr.le η hM E hE
    refine ⟨a, ⟨a, ha, 0, ?_, add_zero a⟩, e, he, hsum⟩
    refine Real.Interval.mem_mat_iff.mpr fun i j => ?_
    show toReal (zero : 𝕋) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ toReal (zero : 𝕋)
    rw [toReal_zero]
    exact ⟨le_rfl, le_rfl⟩
  · refine ⟨((Interval.smul r r A.matInterval).materialiseMat).nominal, ?_, ?_⟩
    · rw [Interval.materialiseMat_eq]
      exact Interval.smul_outer le_rfl le_rfl _ (Zonotope.matInterval_contains _ hM)
    · simp only [hlen, List.length_nil, Nat.add_zero]
      exact MatExp.exponentialRemainder_subset _ η rem hrem

/-- The series of several parameters encloses. -/
private theorem aux_mixed {A : Zonotope (Mat 𝕋 n n)} {r : 𝕋} (hr : 0 < toReal r) {k η : ℕ}
    (hk : 2 ≤ k) (hη : k < η) {M : Mat ℝ n n} (hM : M ∈ A.toSet) : -- --- CONCL ---
    ∀ S ∈ LinParamSys.step_seriesMixed A r k η, S.Encloses (toReal r • M) := by -- --- PROOF ---
  intro S hS
  simp only [LinParamSys.step_seriesMixed, Option.mem_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hS
  obtain ⟨rem, hrem, rest, hrest, rfl⟩ := hS
  set rA := (Zonotope.matSmul r r A).materialiseMat with hrA
  set P := toReal r • M with hP
  set dep := MatExp.dependentTermsZonoFloat
    (Zonotope.matSmul (divDown one r) (divUp one r) rA).materialiseMat r with hdep
  -- 1. the first power, the square and the sum up to the second order
  have hP1 : P ∈ rA.toSet := by
    rw [hrA, Zonotope.materialiseMat_eq]
    exact Zonotope.matSmul_outer le_rfl le_rfl A hM
  have hinv : (toReal r)⁻¹ • P
      ∈ (Zonotope.matSmul (divDown one r) (divUp one r) rA).materialiseMat.toSet := by
    have h1 := divDown_le_div (one : 𝕋) r hr
    have h2 := div_le_divUp (one : 𝕋) r hr
    rw [toReal_one, one_div] at h1 h2
    rw [Zonotope.materialiseMat_eq]
    exact Zonotope.matSmul_outer h1 h2 rA hP1
  have hterms := MatExp.dependentTermsZonoFloat_outer _ r hinv
  rw [smul_inv_smul₀ hr.ne'] at hterms
  have hP2 : P ^ 2 ∈ dep.1.toSet := by rw [pow_two]; exact hterms.1
  have hT2 : Real.MatExp.expTaylor P 2 ∈ dep.2.toSet := by
    have h : Real.MatExp.expTaylor P 2 = 1 + P + (1 / 2 : ℝ) • (P * P) := by
      simp [Real.MatExp.expTaylor, Finset.sum_range_succ, pow_two, Nat.factorial]
    rw [h]
    exact hterms.2
  -- 2. the powers of the higher orders, and the sum with their terms
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at hrest ⊢
  obtain ⟨hlen, hhigh⟩ := aux_powers hP1 j 3 _ (aux_next hP1 hP2)
  have hsum := aux_sum _ 3 _ _ hT2 hhigh
  have hTk : Real.MatExp.expTaylor P 2 + ∑ l ∈ Finset.range j,
      ((Nat.factorial (3 + l) : ℝ)⁻¹) • P ^ (3 + l) = Real.MatExp.expTaylor P (j + 2) := by
    conv_rhs => rw [Real.MatExp.expTaylor, show j + 2 + 1 = 3 + j by omega, Finset.sum_range_add]
    rfl
  rw [hlen, hTk] at hsum
  -- 3. the interval powers
  set box := rA.matInterval.materialiseMat with hbox
  have hPb : P ∈ box.toSet := by
    rw [hbox, Interval.materialiseMat_eq]
    exact Zonotope.matInterval_contains _ hP1
  set next := (Interval.matMul box ((fun R => (Zonotope.matMul R rA).materialiseMat)^[j]
    dep.1).matInterval.materialiseMat).materialiseMat with hnext
  have hPn : P ^ (j + 2 + 1) ∈ next.toSet := by
    rw [hnext, Interval.materialiseMat_eq, pow_succ', Interval.materialiseMat_eq]
    refine Interval.matMul_outer _ _ hPb (Zonotope.matInterval_contains _ ?_)
    have h := aux_last hP1 hP2 j
    rwa [Nat.add_comm 2 j] at h
  have hint : ∀ l : ℕ, P ^ (j + 2 + l + 1)
      ∈ ((fun I => (Interval.matMul I box).materialiseMat)^[l] next).toSet := by
    intro l
    induction l with
    | zero => exact hPn
    | succ l ih =>
      rw [Function.iterate_succ_apply', Interval.materialiseMat_eq,
        show j + 2 + (l + 1) + 1 = j + 2 + l + 1 + 1 by omega, pow_succ]
      exact Interval.matMul_outer _ _ ih hPb
  -- 4. the fields of the enclosure
  have hcount : (rA :: dep.1 :: LinParamSys.step_seriesPowers rA j
      (Zonotope.matMul dep.1 rA).materialiseMat).length = j + 2 := by
    simp only [List.length_cons, hlen]
  refine ⟨⟨_, hsum, exp P - Real.MatExp.expTaylor P (j + 2), ?_, ?_⟩, fun l hl => ?_,
    fun l hl => ?_, ?_, box.nominal, hPb, ?_⟩
  · show _ ∈ (rest.materialiseMat).toSet
    rw [Interval.materialiseMat_eq]
    exact MatExp.mem_expIntervalMixedRest box next hη hPb hPn rest hrest
  · exact add_sub_cancel _ _
  · -- the matrix zonotopes, the first two apart
    match l, hl with
    | 0, _ => simpa using hP1
    | 1, _ => exact hP2
    | l + 2, hl =>
      have h := hhigh l (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hl)
      rwa [show 3 + l = l + 2 + 1 by omega] at h
  · simp only [List.getElem_iterate, hcount]
    exact hint l
  · simp only [hcount, List.length_iterate]
    omega
  · simp only [hcount, List.length_iterate, show j + 2 + (η - (j + 2)) = η by omega]
    exact MatExp.exponentialRemainder_subset box η rem hrem


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.stepSeriesFloat_encloses (A : Zonotope (Mat 𝕋 n n)) (r : 𝕋)
    (k η : ℕ) : -- --- CONCL ---
    ∀ S ∈ LinParamSys.stepSeriesFloat A r k η, 0 < toReal r ∧
      ∀ M ∈ A.toSet, S.Encloses (toReal r • M) := by -- --- PROOF ---
  intro S hS
  unfold LinParamSys.stepSeriesFloat at hS
  split_ifs at hS with h0 h1 hk
  · cases hS
  · rw [not_or, Bool.not_eq_false, not_lt] at h0
    have hr : 0 < toReal r := by
      have h := toReal_lt_of_ltStrict h0.1
      rwa [toReal_zero] at h
    exact ⟨hr, fun M hM => aux_one hr h0.2 h1 hM S hS⟩
  · rw [not_or, Bool.not_eq_false, not_lt] at h0
    have hr : 0 < toReal r := by
      have h := toReal_lt_of_ltStrict h0.1
      rwa [toReal_zero] at h
    exact ⟨hr, fun M hM => aux_mixed hr hk.1 hk.2 hM S hS⟩
  · cases hS

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
