module

public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.AbsPeanoBakerTermMulVecLe
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.AbsTsumLeExpSubExpTaylor
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExistsPeanoBakerExpansion
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.TendstoExpRemainderBoundAtTop

@[expose] public section

/-!
# A run is the sum of all its Peano–Baker terms

A solution of `x(s) = x(0) + ∫₀ˢ A(σ) x(σ) + u(σ) dσ` with `A` in a box and `u` bounded is the
series of its terms applied to `x(0)`
plus the series of the input's terms.

## Inputs
* `B` – interval matrix
* `A` – time-varying matrix
* `u` – input signal
* `x` – run
* `t` – time
* `ν` – input norm bound

## Hypotheses
* `hA` – matrix entries integrable
* `hAB` – matrix stays in the box
* `hu` – input integrable
* `ht` – time nonnegative
* `hxc` – run continuous
* `hx` – run solves the integral equation
* `hν` – input norm bounded

## Conclusion
* both series are summable and add up to the run
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Matrix MeasureTheory Filter NormedSpace Pointwise

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.peanoBaker_tsum_eq {B : Interval (Mat ℝ n n)} {A : ℝ → Mat ℝ n n}
    (hA : ∀ i j a b, IntervalIntegrable (fun s => A s i j) volume a b)
    (hAB : ∀ s, A s ∈ B.toSet) {u : ℝ → Vec ℝ n}
    (hu : ∀ a b, IntervalIntegrable u volume a b)
    {x : ℝ → Vec ℝ n} {t : ℝ} (ht : 0 ≤ t) (hxc : ContinuousOn x (Set.Icc 0 t))
    (hx : ∀ s ∈ Set.Icc 0 t, x s = x 0 + ∫ σ in (0:ℝ)..s, (A σ *ᵥ x σ + u σ)) {ν : ℝ}
    (hν : ∀ s ∈ Set.Icc 0 t, ‖u s‖ ≤ ν) : -- --- CONCL ---
    Summable (fun k => MatExp.peanoBakerTerm A k t *ᵥ x 0) ∧
      Summable (fun k => MatExp.peanoBakerInputTerm A u k t) ∧
      x t = ∑' k, MatExp.peanoBakerTerm A k t *ᵥ x 0
        + ∑' k, MatExp.peanoBakerInputTerm A u k t := by -- --- PROOF ---
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans (hν 0 ⟨le_rfl, ht⟩)
  have hBm : ∀ s i j, |A s i j| ≤ B.absMax i j := fun s i j => by
    have h := Interval.mem_mat_iff.mp (hAB s) i j
    exact abs_le_max_abs_abs h.1 h.2
  have hbnd := MatExp.abs_peanoBakerTerm_mulVec_le hA hBm
  -- the entry bounds, as terms of the series of `e^{t B}`
  have hpow : ∀ (k : ℕ) (c : Vec ℝ n) (i : Fin n),
      t ^ k / (Nat.factorial k : ℝ) * ((B.absMax ^ k) *ᵥ c) i
        = (((Nat.factorial k : ℝ)⁻¹ • (t • B.absMax) ^ k) *ᵥ c) i := fun k c i => by
    rw [smul_pow, smul_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hp : Summable fun k => MatExp.peanoBakerTerm A k t *ᵥ x 0 :=
    (MatExp.abs_tsum_le_exp_sub_expTaylor (t • B.absMax) (fun j => |x 0 j|)
      (fun k i => (hbnd.1 (x 0) k t ht i).trans_eq (hpow _ _ _)) 0).1
  -- the input's terms are under `t` times those
  have hv : Summable fun k => MatExp.peanoBakerInputTerm A u k t := by
    refine (MatExp.abs_tsum_le_exp_sub_expTaylor (t • B.absMax) (fun _ => t * ν)
      (fun k i => ?_) 0).1
    have h := hbnd.2 hu (ν := fun _ => ν) (t := t)
      (fun s hs j => (norm_le_pi_norm (u s) j).trans (hν s hs)) k t ⟨ht, le_rfl⟩ i
    rw [← hpow]
    have hB0 : 0 ≤ ((B.absMax ^ k) *ᵥ fun _ => ν) i := by
      show 0 ≤ ∑ j, (B.absMax ^ k) i j * ν
      refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ hν0
      exact Matrix.pow_apply_nonneg (fun a b => (abs_nonneg _).trans (hBm 0 a b)) k i j
    have hfac : t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
        ≤ t ^ k / (Nat.factorial k : ℝ) * t := by
      rw [pow_succ, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
    -- so under the series of `t B` at `t ν`
    refine (h.trans (mul_le_mul_of_nonneg_right hfac hB0)).trans_eq ?_
    rw [mul_assoc]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨hp, hv, ?_⟩
  -- the partial sums tend to the run, as the remainder of the expansion vanishes
  have hR := MatExp.tendsto_expRemainderBound_atTop (Interval.smul t B).absMax
  have hε : ∀ᶠ η : ℕ in atTop, ‖(Interval.smul t B).absMax‖ / ((η : ℝ) + 2) < 1 := by
    have h : Tendsto (fun η : ℕ => ‖(Interval.smul t B).absMax‖ / ((η : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact h.eventually_lt_const zero_lt_one
  have hsum := (hp.hasSum.add hv.hasSum).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hx' : Tendsto (fun η : ℕ => ∑ k ∈ Finset.range (η + 1),
      (MatExp.peanoBakerTerm A k t *ᵥ x 0 + MatExp.peanoBakerInputTerm A u k t))
      atTop (nhds (x t)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (g := fun η =>
      (‖x 0‖ + t * ν) * MatExp.expRemainderBound (Interval.smul t B).absMax η)
      (Eventually.of_forall fun _ => norm_nonneg _) (hε.mono fun η h => ?_) ?_)
    · obtain ⟨ρh, ρu, hρh, hρu, heq⟩ :=
        MatExp.exists_peanoBaker_expansion hA hAB hu ht hxc hx hν η h
      rw [norm_sub_rev, heq, Finset.sum_add_distrib, add_add_add_comm, add_sub_cancel_left,
        add_mul]
      exact (norm_add_le _ _).trans (add_le_add hρh hρu)
    · simpa using hR.const_mul (‖x 0‖ + t * ν)
  exact tendsto_nhds_unique hx' hsum

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
