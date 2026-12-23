module

public import CORALean.ContDynamics.NonlinearSys.Definitions.IsFlow
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprDiffHasDerivAt
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularAtEventually
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
# A flow cannot reach the zero set of a function that decreases along it there

A run that stays where `e ≤ 0` and ends after a positive time where `e = 0` cannot have a growth
`∑ⱼ ∂e/∂xⱼ fⱼ(x, u)` below zero at its end for every admissible input: it would come from `e > 0`.
The input is only measurable, so the run need not be differentiable. The growth, with the gradient
at one state and the flow at another, stays below zero near the end for all inputs at once (the
input set is compact), and by the mean value theorem `e` changes over a short interval before the
end by the integral of such a growth with one fixed gradient.

## Inputs
* `sys` – the system
* `U` – input set
* `e` – tree of the function of the state
* `τ` – length of the run
* `x` – the run

## Hypotheses
* `hU` – the input set is compact
* `hx` – `x` is a flow of the system
* `hτ` – the run has a positive length
* `hle` – the function is at most zero along the run
* `h0` – and at least zero at its end
* `hreg` – the function is smooth at the end
* `hdreg` – and so are its derivatives
* `hf` – the field is continuous at the end, at every input
* `hneg` – the growth at the end is below zero for every input

## Conclusion
* there is no such run, which is `False`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic Filter Topology MeasureTheory Set

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.IsFlow.not_inward {sys : NonlinearSys n m} {U : Set (Vec ℝ m)}
    (hU : IsCompact U) {e : DynExpr 𝕋} {τ : ℝ} {x : ℝ → Vec ℝ n} (hx : sys.IsFlow U τ x)
    (hτ : 0 < τ) (hle : ∀ t ∈ Icc 0 τ, e.eval (x t) (Fin.elim0 : Vec ℝ 0) ≤ 0)
    (h0 : 0 ≤ e.eval (x τ) (Fin.elim0 : Vec ℝ 0))
    (hreg : e.IsRegularAt (x τ) (Fin.elim0 : Vec ℝ 0))
    (hdreg : ∀ j : Fin n, (e.diff n j).IsRegularAt (x τ) (Fin.elim0 : Vec ℝ 0))
    (hf : ∀ u ∈ U, ContinuousAt (fun p : Vec ℝ n × Vec ℝ m => sys.f p.1 p.2) (x τ, u))
    (hneg : ∀ u ∈ U, ∑ j : Fin n, (e.diff n j).eval (x τ) (Fin.elim0 : Vec ℝ 0) * sys.f (x τ) u j
      < 0) : -- --- CONCL ---
    False := by -- --- PROOF ---
  obtain ⟨u, y, traj⟩ := hx
  set o : Vec ℝ 0 := Fin.elim0 with ho
  have hτmem : τ ∈ Icc 0 τ := ⟨hτ.le, le_rfl⟩
  -- 1. near the end, the gradient at one state times the flow at another is below zero
  have hpair : ContinuousAt (fun z : Vec ℝ n => (z, o)) (x τ) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hgrad : ∀ j : Fin n, ContinuousAt (fun z => (e.diff n j).eval z o) (x τ) := fun j =>
    ContinuousAt.comp (g := fun w : Vec ℝ n × Vec ℝ 0 => (e.diff n j).eval w.1 w.2)
      (f := fun z => (z, o)) ((hdreg j).contDiffAt (k := 1)).continuousAt hpair
  have hnear : ∀ᶠ z : Vec ℝ n × Vec ℝ n in 𝓝 (x τ, x τ), ∀ u ∈ U,
      ∑ j : Fin n, (e.diff n j).eval z.1 o * sys.f z.2 u j < 0 := by
    refine hU.eventually_forall_of_forall_eventually fun u hu => ?_
    refine ContinuousAt.eventually_lt (f := fun w : (Vec ℝ n × Vec ℝ n) × Vec ℝ m =>
      ∑ j : Fin n, (e.diff n j).eval w.1.1 o * sys.f w.1.2 w.2 j) ?_ continuousAt_const (hneg u hu)
    refine tendsto_finsetSum _ fun j _ => ?_
    -- the gradient depends on the first state, the flow on the second and the input
    refine ContinuousAt.mul ?_ ?_
    · exact ContinuousAt.comp (g := fun z => (e.diff n j).eval z o)
        (f := fun w : (Vec ℝ n × Vec ℝ n) × Vec ℝ m => w.1.1) (hgrad j)
        (continuous_fst.comp continuous_fst).continuousAt
    · exact (continuous_apply j).continuousAt.comp
        (ContinuousAt.comp (g := fun p : Vec ℝ n × Vec ℝ m => sys.f p.1 p.2)
          (f := fun w : (Vec ℝ n × Vec ℝ n) × Vec ℝ m => (w.1.2, w.2)) (hf u hu)
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousAt)
  have hsmooth : ∀ᶠ z in 𝓝 (x τ), e.IsRegularAt z o :=
    hpair.eventually (DynExpr.IsRegularAt.eventually (z := (x τ, o)) hreg)
  rw [nhds_prod_eq] at hnear
  obtain ⟨ε₁, hε₁, h1⟩ := (Metric.nhds_basis_ball.prod_self.eventually_iff).mp hnear
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.eventually_nhds_iff_ball.mp hsmooth
  set ε := min ε₁ ε₂
  have hb1 : Metric.ball (x τ) ε ⊆ Metric.ball (x τ) ε₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hb2 : Metric.ball (x τ) ε ⊆ Metric.ball (x τ) ε₂ :=
    Metric.ball_subset_ball (min_le_right _ _)
  -- 2. the run is there on a short interval before the end
  obtain ⟨δ, hδ, hδx⟩ := Metric.continuousWithinAt_iff.mp (traj.cont τ hτmem) ε (lt_min hε₁ hε₂)
  set s := max 0 (τ - δ / 2) with hs
  have hs0 : 0 ≤ s := le_max_left _ _
  have hsτ : s < τ := max_lt hτ (by linarith)
  have hball : ∀ r ∈ Icc s τ, x r ∈ Metric.ball (x τ) ε := fun r hr => by
    refine hδx ⟨hs0.trans hr.1, hr.2⟩ ?_
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hr.2])]
    linarith [(le_max_right 0 (τ - δ / 2)).trans hr.1]
  -- 3. the mean value theorem on the segment from `x s` to `x τ`
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1, x s + r • (x τ - x s) ∈ Metric.ball (x τ) ε := fun r hr =>
    (convex_ball (x τ) ε).add_smul_sub_mem (hball s ⟨le_rfl, hsτ.le⟩)
      (hball τ ⟨hsτ.le, le_rfl⟩) hr
  have ho' : ∀ r : ℝ, o + r • o = o := fun r => funext fun i => i.elim0
  have hder : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => e.eval (x s + r • (x τ - x s)) o)
      (∑ j : Fin n, (e.diff n j).eval (x s + r • (x τ - x s)) o * (x τ - x s) j) r := fun r hr => by
    have hd := DynExpr.hasDerivAt_eval_line (e := e) (x := x s) (dx := x τ - x s) (u := o)
      (du := o) (t := r) (by rw [ho']; exact h2 _ (hb2 (hseg r hr)))
    simp only [ho'] at hd
    refine hd.congr_deriv ?_
    exact Finset.sum_congr rfl fun j _ => by
      rw [show Fin.append (x τ - x s) o j = (x τ - x s) j from Fin.append_left _ _ j]
  obtain ⟨r, hr, hslope⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun r hr => (hder r hr).continuousAt.continuousWithinAt)
    fun r hr => hder r (Ioo_subset_Icc_self hr)
  set ξ := x s + r • (x τ - x s) with hξ
  have hξb := hseg r (Ioo_subset_Icc_self hr)
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, div_one] at hslope
  -- 4. the change of the state is the integral of the flow, with the gradient at `ξ` below zero
  have hi : ∀ t ∈ Icc 0 τ, IntervalIntegrable (fun r => sys.f (x r) (u r)) volume 0 t :=
    traj.integrable
  have hsmem : s ∈ Icc 0 τ := ⟨hs0, hsτ.le⟩
  have hint : IntervalIntegrable (fun r => sys.f (x r) (u r)) volume s τ :=
    (hi s hsmem).symm.trans (hi τ hτmem)
  have hdiff : x τ - x s = ∫ r in s..τ, sys.f (x r) (u r) := by
    rw [traj.flow τ hτmem, traj.flow s hsmem, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hi τ hτmem) (hi s hsmem)]
  set g : Vec ℝ n →L[ℝ] ℝ :=
    ∑ j : Fin n, (e.diff n j).eval ξ o • ContinuousLinearMap.proj (R := ℝ) j with hg
  have hgapp : ∀ v, g v = ∑ j : Fin n, (e.diff n j).eval ξ o * v j := fun v => by
    simp [hg]
  have hpos : 0 < ∫ r in s..τ, -g (sys.f (x r) (u r)) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun r hr => ?_) hsτ
    · exact IntervalIntegrable.neg ⟨g.integrable_comp hint.1, g.integrable_comp hint.2⟩
    · rw [hgapp, neg_pos]
      exact h1 (mk_mem_prod (hb1 hξb) (hb1 (hball r (Ioo_subset_Icc_self hr))))
        (u r) (traj.input r ⟨hs0.trans hr.1.le, hr.2.le⟩)
  rw [intervalIntegral.integral_neg, g.intervalIntegral_comp_comm hint, ← hdiff, hgapp, hslope,
    neg_pos] at hpos
  -- the function would be above zero at `s`
  linarith [hle s hsmem]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
