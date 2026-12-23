module

public import CORALean.ContDynamics.LinearSys.Operations.InputReach
public import CORALean.ContDynamics.LinearSys.Theorems.IntervalIntegrableExpSubMulVec
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.SimpleFuncDense

@[expose] public section

/-!
# The input-reachable set of the states closed under the dynamics

Let `P` select components of the state (or be any matrix) with `P A = A' P`. Then `P` carries the
flow of `A` to that of `A'`, and the contributions of the inputs `U` onto those of `P U`: every
contribution of `U` is carried to one of `P U`, and every contribution of `P U` is approached by
carried ones. The second part needs an input `u` with `P u = v` for a measurable `v`; a simple
function near `v` has finitely many values, so a preimage of each suffices.

## Inputs
* `sys` – a system
* `sys'` – the system of the selected states
* `P` – the selection
* `U` – the input set
* `t` – time

## Hypotheses
* `hP` – `P A = A' P`
* `hU` – `U` is bounded
* `ht` – the time is nonnegative

## Conclusion
* `P e^{tA} = e^{tA'} P`; `P` carries `P^R(t)` of `U` into that of `P U`; every point of the
  latter is within any `ε > 0` of a carried point
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix ContSetLike Scalar NormedSpace MeasureTheory Filter Topology

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n m : ℕ} {𝕋 : Type} [Scalar 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `P A = A' P` passes to the exponentials. -/
private lemma aux_exp {A : Mat ℝ n n} {A' : Mat ℝ m m} {P : Mat ℝ m n} (hP : P * A = A' * P)
    (t : ℝ) : -- --- CONCL ---
    P * exp (t • A) = exp (t • A') * P := by -- --- PROOF ---
  have hpow : ∀ k : ℕ, P * (t • A) ^ k = (t • A') ^ k * P := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, Matrix.mul_smul, hP, pow_succ,
        Matrix.mul_assoc, Matrix.smul_mul]
  have h₁ := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • A)).map
    (Matrix.addMonoidHomMulLeft (l := Fin m) P) (continuous_const.matrix_mul continuous_id)
  have h₂ := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • A')).map
    (Matrix.addMonoidHomMulRight (l := Fin m) P) (continuous_id.matrix_mul continuous_const)
  refine h₁.unique (h₂.congr_fun ?_)
  intro k
  simp [NormedSpace.expSeries_apply_eq, hpow]

/-- A contribution of `U` is carried to one of `P U`. -/
private lemma aux_carry (P : Mat ℝ m n) (f : ℝ → Vec ℝ n) {t : ℝ}
    (hf : IntervalIntegrable f volume 0 t) :
    P *ᵥ (∫ s in (0:ℝ)..t, f s) = ∫ s in (0:ℝ)..t, P *ᵥ f s :=
  ((Matrix.mulVecLin P).toContinuousLinearMap.intervalIntegral_comp_comm hf).symm


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.inputReach_select (sys : LinearSys 𝕋 n) (sys' : LinearSys 𝕋 m) (P : Mat ℝ m n)
    (hP : P * toRealMat sys.A = toRealMat sys'.A * P) {U : Set (Vec ℝ n)}
    (hU : Bornology.IsBounded U) {t : ℝ} (ht : 0 ≤ t) : -- --- CONCL ---
    P * exp (t • toRealMat sys.A) = exp (t • toRealMat sys'.A) * P ∧
      (∀ y ∈ sys.inputReach (S := ExactSet) U t,
        P *ᵥ y ∈ sys'.inputReach (S := ExactSet) ((fun x => P *ᵥ x) '' U) t) ∧
      ∀ y' ∈ sys'.inputReach (S := ExactSet) ((fun x => P *ᵥ x) '' U) t, ∀ ε > 0,
        ∃ y ∈ sys.inputReach (S := ExactSet) U t, ‖P *ᵥ y - y'‖ < ε := by -- --- PROOF ---
  set A := toRealMat sys.A
  set A' := toRealMat sys'.A
  have hcont : Continuous fun x : Vec ℝ n => P *ᵥ x := by fun_prop
  -- the integral of a contribution, carried
  have hint : ∀ u : ℝ → Vec ℝ n, (∀ s ∈ Set.Icc (0:ℝ) t, u s ∈ U) →
      AEStronglyMeasurable u (volume.restrict (Set.Icc 0 t)) →
      P *ᵥ (∫ s in (0:ℝ)..t, exp ((t - s) • A) *ᵥ u s)
        = ∫ s in (0:ℝ)..t, exp ((t - s) • A') *ᵥ (P *ᵥ u s) := by
    intro u hu hm
    rw [aux_carry P _ (intervalIntegrable_expSub_mulVec (S := ExactSet) (U := U) ht hU hu hm)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [Matrix.mulVec_mulVec, aux_exp hP]
  refine ⟨aux_exp hP t, ?_, ?_⟩
  · rintro y ⟨u, hu, hm, rfl⟩
    exact ⟨fun s => P *ᵥ u s, fun s hs => ⟨u s, hu s hs, rfl⟩, hcont.comp_aestronglyMeasurable hm,
      hint u hu hm⟩
  · rintro y' ⟨v, hv, hm, rfl⟩ ε hε
    have hv' : ∀ s ∈ Set.Icc (0:ℝ) t, v s ∈ (fun x => P *ᵥ x) '' U := hv
    obtain ⟨z₀, hz₀⟩ : ((fun x => P *ᵥ x) '' U).Nonempty := ⟨_, hv' 0 ⟨le_rfl, ht⟩⟩
    -- simple functions with values in `P U` near `v`, and a preimage of each value
    have hg : Measurable (hm.mk v) := hm.stronglyMeasurable_mk.measurable
    set a : ℕ → SimpleFunc ℝ (Vec ℝ m) := SimpleFunc.approxOn _ hg _ z₀ hz₀
    have ha : ∀ k s, a k s ∈ (fun x => P *ᵥ x) '' U := SimpleFunc.approxOn_mem hg hz₀
    choose! pre hpreU hpre using fun (z : Vec ℝ m) (hz : z ∈ (fun x => P *ᵥ x) '' U) => hz
    have hum : ∀ k, AEStronglyMeasurable (fun s => pre (a k s)) (volume.restrict (Set.Icc 0 t)) :=
      fun k => ((a k).map pre).stronglyMeasurable.aestronglyMeasurable
    have hbdd' : Bornology.IsBounded ((fun x => P *ᵥ x) '' U) :=
      hU.image (Matrix.mulVecLin P).toContinuousLinearMap
    -- their contributions tend to that of `v`
    have hlim : Tendsto (fun k => ∫ s in (0:ℝ)..t, exp ((t - s) • A') *ᵥ a k s) atTop
        (𝓝 (∫ s in (0:ℝ)..t, exp ((t - s) • A') *ᵥ v s)) := by
      obtain ⟨CU, hCU⟩ := hbdd'.exists_norm_le
      have hE : Continuous fun s : ℝ => exp ((t - s) • A') :=
        NormedSpace.exp_continuous.comp (by fun_prop)
      have hsub : Set.uIoc 0 t ⊆ Set.Icc 0 t := by
        rw [Set.uIoc_of_le ht]; exact Set.Ioc_subset_Icc_self
      have hae := hm.ae_eq_mk
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae
      -- dominated by the longest input
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun s => ‖exp ((t - s) • A')‖ * CU) (.of_forall fun k => ?_) (.of_forall fun k => ?_)
        (by have := hE.norm; exact (this.mul continuous_const).intervalIntegrable _ _) ?_
      · have hi := intervalIntegrable_expSub_mulVec (S := ExactSet) (A := A') (c := t) ht hbdd'
          (u := a k) (fun s _ => ha k s) (a k).stronglyMeasurable.aestronglyMeasurable
        exact (intervalIntegrable_iff.mp hi).aestronglyMeasurable
      · exact .of_forall fun s _ => (Matrix.linfty_opNorm_mulVec _ _).trans
          (mul_le_mul_of_nonneg_left (hCU _ (ha k s)) (norm_nonneg _))
      · filter_upwards [hae] with s hs hmem
        have hs' := hs (hsub hmem)
        have hmk : hm.mk v s ∈ (fun x => P *ᵥ x) '' U := hs' ▸ hv' s (hsub hmem)
        have := SimpleFunc.tendsto_approxOn hg hz₀ (subset_closure hmk)
        rw [hs']
        exact ((Continuous.matrix_mulVec continuous_const continuous_id).tendsto _).comp this
    obtain ⟨k, hk⟩ := ((tendsto_iff_norm_sub_tendsto_zero.mp hlim).eventually
      (gt_mem_nhds hε)).exists
    -- the preimages of a near one are an input of the whole system
    refine ⟨_, ⟨fun s => pre (a k s), fun s _ => hpreU _ (ha k s), hum k, rfl⟩, ?_⟩
    rw [hint _ (fun s _ => hpreU _ (ha k s)) (hum k)]
    simp only [fun s => hpre _ (ha k s)]
    exact hk

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
