module

public import CORALean.ContDynamics.NonlinearSys.Instances
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularAtContDiffAt
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularCheckSound
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachLoopFloatOuterOfLe
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Zonotope.Float.Theorems.ReduceOuter
public import CORALean.Global.LipschitzSolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Where a step's set is regular, a run exists

A step of the reach encloses every run, which says nothing where no run exists. If the trees of the
system are regular on a box that holds the step's box in its interior, they are Lipschitz there, so
that a run from every start state exists and stays inside: it can only leave through the step's set.

## Inputs
* `p` – depth of the elementary functions
* `g` – trees of the system
* `sys` – system
* `fm` – its float model
* `U` – input set
* `options` – options of the reach
* `enlarge` – growth of the guess of the linearization error
* `fuel` – bound on the error iteration
* `step` – algorithm of the linear step
* `R` – start set
* `err` – the error of the step before
* `S` – the sets of the step
* `I` – the box of the step's set
* `B` – a wider box
* `v` – the input held over the step
* `z₀` – the state in `R` that the run starts from

## Hypotheses
* `hg` – the trees denote the system
* `hfm` – the model encloses the system
* `hS` – the step succeeds
* `hI` – `I` is the box of the step's set
* `hwide` – `B` holds `I` in its interior
* `hchk` – the trees are regular on `B`
* `hv` – the input is in the input set
* `hz₀` – the start state is in the start set

## Conclusion
* a run from the start state under the held input exists over the step and ends in its end set
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSetLike Set MeasureTheory
open scoped NNReal

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A run of `ż = F(z)` on `[0, T]`, in integral form. -/
private def aux_IsRun {k : ℕ} (F : (Fin k → ℝ) → (Fin k → ℝ)) (T : ℝ) (z : ℝ → Fin k → ℝ) :
    Prop :=
  ContinuousOn z (Icc 0 T) ∧ ContinuousOn (fun s => F (z s)) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, z t = z 0 + ∫ s in (0:ℝ)..t, F (z s)

/-- `F` Lipschitz on a box, and every solution from `z₀` that stays in the box ends strictly inside
it: then a solution from `z₀` exists on all of `[0, T]`, strictly inside the box. -/
private theorem aux_confined {k : ℕ} {F : (Fin k → ℝ) → (Fin k → ℝ)} {lo hi z₀ : Fin k → ℝ}
    {K : ℝ≥0}
    (hF : LipschitzOnWith K F (Icc lo hi)) (hz : ∀ i, z₀ i ∈ Ioo (lo i) (hi i)) {T : ℝ}
    (hstay : ∀ (z : ℝ → Fin k → ℝ) (τ : ℝ), 0 ≤ τ → τ ≤ T → z 0 = z₀ → ContinuousOn z (Icc 0 τ) →
      ContinuousOn (fun s => F (z s)) (Icc 0 τ) → (∀ t ∈ Icc 0 τ, z t ∈ Icc lo hi) →
      (∀ t ∈ Icc 0 τ, z t = z 0 + ∫ s in (0:ℝ)..t, F (z s)) →
      ∀ i, z τ i ∈ Ioo (lo i) (hi i)) : -- --- CONCL ---
    ∃ z : ℝ → Fin k → ℝ, z 0 = z₀ ∧ ContinuousOn z (Icc 0 T) ∧
      ContinuousOn (fun s => F (z s)) (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, ∀ i, z t i ∈ Ioo (lo i) (hi i)) ∧
      ∀ t ∈ Icc 0 T, z t = z 0 + ∫ s in (0:ℝ)..t, F (z s) := by -- --- PROOF ---
  have hlohi : ∀ i, lo i ≤ hi i := fun i => ((hz i).1.trans (hz i).2).le
  -- the field continued outside the box: it reads the state clamped into the box
  set clamp : (Fin k → ℝ) → (Fin k → ℝ) := fun z i => max (lo i) (min (z i) (hi i)) with hclamp
  have hmaps : ∀ z, clamp z ∈ Icc lo hi := fun z =>
    ⟨fun i => le_max_left _ _, fun i => max_le (hlohi i) (min_le_right _ _)⟩
  have hfix : ∀ z ∈ Icc lo hi, clamp z = z := fun z h => by
    funext i
    simp only [hclamp, min_eq_left (h.2 i), max_eq_right (h.1 i)]
  -- the clamp is a contraction in every coordinate
  have hclip : LipschitzWith 1 clamp := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun i => le_trans ?_ (dist_le_pi_dist a b i)
    simp only [Real.dist_eq, hclamp]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))
  have hg : LipschitzWith (K * 1) (fun z => F (clamp z)) := by
    rw [← lipschitzOnWith_univ]
    exact hF.comp hclip.lipschitzOnWith fun z _ => hmaps z
  -- its solution, on all of `[0, T]`
  obtain ⟨z, hz0, hder⟩ := lipschitzSolution hg z₀ T
  have hcont : ContinuousOn z (Icc 0 T) := fun t ht => (hder t ht).continuousAt.continuousWithinAt
  -- where the solution stays in the box, it solves the field itself
  have hrun : ∀ τ, τ ≤ T → (∀ t ∈ Icc 0 τ, z t ∈ Icc lo hi) →
      ContinuousOn (fun s => F (z s)) (Icc 0 τ) ∧
        ∀ t ∈ Icc 0 τ, z t = z 0 + ∫ s in (0:ℝ)..t, F (z s) := by
    intro τ hτ hin
    -- the continued field is the field there, so the derivative integrates to the integral form
    have hsub : Icc 0 τ ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl hτ
    have hFz : ContinuousOn (fun s => F (z s)) (Icc 0 τ) :=
      hF.continuousOn.comp (hcont.mono hsub) hin
    refine ⟨hFz, fun t ht => ?_⟩
    have hsub' : uIcc 0 t ⊆ Icc 0 τ := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2
    have hint : (∫ s in (0:ℝ)..t, F (z s)) = z t - z 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => ?_)
        (hFz.mono hsub').intervalIntegrable
      have h := hder s (hsub (hsub' hs))
      rwa [hfix _ (hin s (hsub' hs))] at h
    rw [hint]
    abel
  -- no first time at which the solution is not strictly inside
  have hin : ∀ t ∈ Icc 0 T, ∀ i, z t i ∈ Ioo (lo i) (hi i) := by
    by_contra hne
    push Not at hne
    set I : Set (Fin k → ℝ) := Set.pi univ fun i => Ioo (lo i) (hi i) with hI
    have hIo : IsOpen I := isOpen_set_pi finite_univ fun i _ => isOpen_Ioo
    have hmemI : ∀ y, y ∈ I ↔ ∀ i, y i ∈ Ioo (lo i) (hi i) := fun y => by simp [hI]
    set E : Set ℝ := Icc 0 T ∩ z ⁻¹' Iᶜ with hE
    -- the times outside of the open box are closed, so there is a first one
    have hEc : IsClosed E := hcont.preimage_isClosed_of_isClosed isClosed_Icc hIo.isClosed_compl
    have hEne : E.Nonempty := by
      obtain ⟨t, ht, i, hi'⟩ := hne
      exact ⟨t, ht, fun h => hi' ((hmemI _).1 h i)⟩
    have hEbdd : BddBelow E := ⟨0, fun t ht => ht.1.1⟩
    set τ := sInf E with hτdef
    have hτ : τ ∈ E := hEc.csInf_mem hEne hEbdd
    have hτ0 : 0 < τ := by
      refine lt_of_le_of_ne hτ.1.1 fun h => hτ.2 ?_
      rw [← h, hz0, hmemI]
      exact hz
    have hbefore : ∀ t ∈ Ico 0 τ, z t ∈ Icc lo hi := by
      intro t ht
      have htI : z t ∈ I := by
        by_contra h
        exact absurd (csInf_le hEbdd ⟨⟨ht.1, ht.2.le.trans hτ.1.2⟩, h⟩) (not_le.2 ht.2)
      rw [hmemI] at htI
      exact ⟨fun i => (htI i).1.le, fun i => (htI i).2.le⟩
    -- at the first exit the solution is still in the closed box, as a limit
    have hupto : ∀ t ∈ Icc 0 τ, z t ∈ Icc lo hi := by
      intro t ht
      rcases ht.2.lt_or_eq with h | h
      · exact hbefore t ⟨ht.1, h⟩
      · have hc : ContinuousWithinAt z (Ico 0 τ) τ :=
          (hcont τ hτ.1).mono fun s hs => ⟨hs.1, hs.2.le.trans hτ.1.2⟩
        have hcl : τ ∈ closure (Ico 0 τ) := by
          rw [closure_Ico hτ0.ne]
          exact ⟨hτ0.le, le_rfl⟩
        rw [h]
        exact isClosed_Icc.closure_subset (hc.mem_closure hcl hbefore)
    -- so it solves the field up to there, and ends strictly inside after all
    obtain ⟨hFz, heq⟩ := hrun τ hτ.1.2 hupto
    have hτI := hstay z τ hτ0.le hτ.1.2 hz0 (hcont.mono (Icc_subset_Icc le_rfl hτ.1.2)) hFz hupto
      heq
    exact hτ.2 ((hmemI _).2 hτI)
  obtain ⟨hFz, heq⟩ := hrun T le_rfl fun t ht =>
    ⟨fun i => (hin t ht i).1.le, fun i => (hin t ht i).2.le⟩
  exact ⟨z, hz0, hcont, hFz, hin, heq⟩


-- =======================================  MAIN THEOREM  ======================================= --

/-- A step whose trees are regular about its set has a run from every state of its start set, and
the run ends in the step's end set. -/
theorem NonlinearSys.exists_run_of_regular {p : ℕ} {g : Fin n → DynExpr 𝕋} {sys : NonlinearSys n m}
    (hg : ∀ z v, sys.f z v = fun i => (g i).eval z v)
    {fm : NonlinearSys.FloatHessModel 𝕋 n m} (hfm : fm.Encloses sys)
    {U : Zonotope (Vec 𝕋 m)} {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋} {fuel : ℕ}
    {step : NonlinearSys.LinearStep} {R : Zonotope (Vec 𝕋 n)} {err : Vec 𝕋 n}
    {S : Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) × Vec 𝕋 n}
    (hS : S ∈ fm.linReachLoopFloat U options enlarge fuel R err none step)
    {I : Interval (Vec 𝕋 n)} (hI : I = (S.1.reduce options.ρ).materialise.interval)
    {B : Interval (Vec 𝕋 n)} (hwide : ∀ i, toReal (B.inf i) < toReal (I.inf i) ∧
      toReal (I.sup i) < toReal (B.sup i))
    (hchk : ∀ i, (g i).isRegularCheck p B U.interval = true)
    {v : Vec ℝ m} (hv : v ∈ U.toSet) {z₀ : Vec ℝ n} (hz₀ : z₀ ∈ R.toSet) : -- --- CONCL ---
    0 < toReal options.Δt ∧ ∃ z : ℝ → Vec ℝ n, z 0 = z₀ ∧
      ContinuousOn z (Icc 0 (toReal options.Δt)) ∧
      ContinuousOn (fun s => sys.f (z s) v) (Icc 0 (toReal options.Δt)) ∧
      (∀ t ∈ Icc 0 (toReal options.Δt), z t = z 0 + ∫ s in (0:ℝ)..t, sys.f (z s) v) ∧
      z (toReal options.Δt) ∈ (S.2.1.reduce options.ρ).materialise.toSet := by -- --- PROOF ---
  obtain ⟨hΔt, hout⟩ := hfm.linReachLoopFloat_outer_of_le S.1 S.2.1 S.2.2 hS
  refine ⟨hΔt, ?_⟩
  set F : Vec ℝ n → Vec ℝ n := fun y => sys.f y v with hF
  subst hI
  set I := (S.1.reduce options.ρ).materialise.interval with hI
  -- 1. a run of the field on `[0, τ]` is a trajectory, so it is in the step's sets
  have henc : ∀ (z : ℝ → Vec ℝ n) (τ : ℝ), 0 ≤ τ → τ ≤ toReal options.Δt → z 0 = z₀ →
      aux_IsRun F τ z → (∀ t ∈ Icc 0 τ, z t ∈ I.toSet) ∧
        (τ = toReal options.Δt → z τ ∈ S.2.1.toSet) := by
    intro z τ hτ hτΔ hz0 hrun
    have traj : sys.IsTrajectory (S := ExactSet) (Icc 0 τ) R.toSet U.toSet z (fun _ => v)
        (fun t => sys.g (z t) v) :=
      { init := by rw [hz0]; exact hz₀
        input := fun _ _ => hv
        meas := hrun.2.1.aestronglyMeasurable measurableSet_Icc
        integrable := fun t ht => (hrun.2.1.mono (by
          rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
        cont := hrun.1
        flow := hrun.2.2
        output := fun _ _ => rfl }
    obtain ⟨h1, h2⟩ := hout hτ hτΔ traj
    refine ⟨fun t ht => ?_, h2⟩
    have h := Zonotope.reduce_outer S.1 options.ρ (h1 t ht)
    rw [← Zonotope.materialise_eq (S.1.reduce options.ρ)] at h
    exact Zonotope.interval_contains _ h
  -- 2. the start state is in the step's box: the run of no length
  have h0 : z₀ ∈ I.toSet := by
    have hrun : aux_IsRun F 0 (fun _ => z₀) := by
      refine ⟨continuousOn_const, continuousOn_const, fun t ht => ?_⟩
      rw [le_antisymm ht.2 ht.1, intervalIntegral.integral_same, add_zero]
    exact (henc _ 0 le_rfl hΔt.le rfl hrun).1 0 ⟨le_rfl, le_rfl⟩
  -- 3. the box of the check holds the step's box in its interior
  set lo : Vec ℝ n := fun i => toReal (B.inf i)
  set hi : Vec ℝ n := fun i => toReal (B.sup i)
  have hin : ∀ y ∈ I.toSet, ∀ i, y i ∈ Ioo (lo i) (hi i) := by
    intro y hy i
    have hy' := Interval.mem_vec_iff.mp hy i
    exact ⟨(hwide i).1.trans_le hy'.1, hy'.2.trans_lt (hwide i).2⟩
  have hBox : ∀ y ∈ Icc lo hi, y ∈ B.toSet := fun y hy =>
    Interval.mem_vec_iff.mpr fun i => ⟨hy.1 i, hy.2 i⟩
  -- 4. the field is smooth on that box, so Lipschitz there
  have hsmooth : ContDiffOn ℝ 1 F (Icc lo hi) := by
    have hFg : F = fun y i => (g i).eval y v := funext fun y => hg y v
    rw [hFg]
    refine contDiffOn_pi.2 fun i y hy => ContDiffAt.contDiffWithinAt ?_
    have hr := (DynExpr.isRegularCheck_sound (hchk i)).2 y (hBox y hy) v
      (Zonotope.interval_contains U hv)
    exact (hr.contDiffAt (k := 1)).comp y (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨K, hK⟩ := hsmooth.exists_lipschitzOnWith one_ne_zero (convex_Icc lo hi) isCompact_Icc
  -- 5. the runs that stay in the box end strictly inside it
  obtain ⟨z, hz0, hc, hFc, hinside, heq⟩ := aux_confined hK (hin z₀ h0)
    (T := toReal options.Δt) fun z τ hτ hτΔ hz0 hc hFc _ heq =>
      hin _ ((henc z τ hτ hτΔ hz0 ⟨hc, hFc, heq⟩).1 τ ⟨hτ, le_rfl⟩)
  have hrun : aux_IsRun F (toReal options.Δt) z := ⟨hc, hFc, heq⟩
  refine ⟨z, hz0, hc, hFc, heq, ?_⟩
  rw [Zonotope.materialise_eq]
  exact Zonotope.reduce_outer S.2.1 options.ρ ((henc z _ hΔt.le le_rfl hz0 hrun).2 rfl)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
