module

public import CORALean.ContDynamics.NeurNetContrSys.Definitions.IsTrajectoryTo
public import CORALean.ContDynamics.NeurNetContrSys.Operations.AugmentNonlin
public import CORALean.ContDynamics.NeurNetContrSys.Operations.FalsifyTreesFloat
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.AugmentTreeEval
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.ControlNetEncloseTracks
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.JointMem
public import CORALean.ContDynamics.NonlinearSys.Instances
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularAtContDiffAt
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularCheckSound
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachLoopFloatOuterOfLe
public import CORALean.ContDynamics.Reach.Theorems.PeriodsSpec
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Zonotope.Float.Theorems.ProjectOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ReduceOuter
public import CORALean.Global.LipschitzSolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# A falsified closed loop has a run that violates

Where `falsifyTreesFloat` returns a time `t`, a run of the loop from `x₀` under the input `u`
exists on `[0, t]`, and at `t` it violates a specification that is active then.

## Inputs
* `M` – number of plant inputs
* `sys` – closed loop
* `p` – depth of the elementary functions
* `f` – trees of the plant
* `N` – network
* `x₀` – start state
* `u` – external input, held
* `options` – options of the reach
* `dt` – control period
* `tFinal` – horizon
* `Δts` – step sizes of a period
* `last` – step sizes of the rest
* `enlarge` – growth of the guess of the linearization error
* `fuel` – bound on the error iteration
* `step` – algorithm of the linear step
* `specs` – specifications

## Hypotheses
* `hf` – the trees denote the plant
* `hdt` – `dt` is the loop's control period

## Conclusion
* at every time the certificate returns, a run from `x₀` exists that violates a specification
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSetLike Set MeasureTheory Matrix
open scoped NNReal

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m e : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A run of `ż = F(z)` on `[0, T]`, in integral form. -/
private def aux_IsRun {k : ℕ} (F : (Fin k → ℝ) → (Fin k → ℝ)) (T : ℝ) (z : ℝ → Fin k → ℝ) :
    Prop :=
  ContinuousOn z (Icc 0 T) ∧ ContinuousOn (fun s => F (z s)) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, z t = z 0 + ∫ s in (0:ℝ)..t, F (z s)

/-- A run on `[0, T]` is one on the same interval as any function equal to it there. -/
private theorem aux_congr {k : ℕ} {F : (Fin k → ℝ) → (Fin k → ℝ)} {T : ℝ} {z z' : ℝ → Fin k → ℝ}
    (h : aux_IsRun F T z) (heq : EqOn z' z (Icc 0 T)) : -- --- CONCL ---
    aux_IsRun F T z' := by -- --- PROOF ---
  have hF : EqOn (fun s => F (z' s)) (fun s => F (z s)) (Icc 0 T) := fun s hs =>
    congrArg F (heq hs)
  refine ⟨h.1.congr heq, h.2.1.congr hF, fun t ht => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  rw [heq ht, heq h0, intervalIntegral.integral_congr (hF.mono hsub)]
  exact h.2.2 t ht

/-- Two runs, the second from where the first ends, are one run. -/
private theorem aux_glue {k : ℕ} {F : (Fin k → ℝ) → (Fin k → ℝ)} {a b : ℝ} {z w : ℝ → Fin k → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : aux_IsRun F a z) (hw : aux_IsRun F b w)
    (hzw : w 0 = z a) : -- --- CONCL ---
    aux_IsRun F (a + b) (fun s => if s ≤ a then z s else w (s - a)) := by -- --- PROOF ---
  set y : ℝ → Fin k → ℝ := fun s => if s ≤ a then z s else w (s - a) with hy
  have hmaps : MapsTo (fun s => s - a) (Icc a (a + b)) (Icc 0 b) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hl : EqOn y z (Icc 0 a) := fun s hs => if_pos hs.2
  have hr : EqOn y (fun s => w (s - a)) (Icc a (a + b)) := fun s hs => by
    rcases hs.1.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    · rw [hy, ← h]
      simp [hzw]
  have hsplit : Icc 0 (a + b) = Icc 0 a ∪ Icc a (a + b) :=
    (Icc_union_Icc_eq_Icc ha (by linarith)).symm
  -- continuity on the two pieces
  have hcont : ∀ {g : ℝ → Fin k → ℝ}, ContinuousOn g (Icc 0 a) →
      ContinuousOn g (Icc a (a + b)) → ContinuousOn g (Icc 0 (a + b)) := fun h1 h2 => by
    rw [hsplit]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hy1 : ContinuousOn y (Icc 0 (a + b)) := hcont (hz.1.congr hl)
    ((hw.1.comp (continuous_id.sub continuous_const).continuousOn hmaps).congr hr)
  have hF1 : EqOn (fun s => F (y s)) (fun s => F (z s)) (Icc 0 a) := fun s hs => congrArg F (hl hs)
  have hF2 : EqOn (fun s => F (y s)) (fun s => F (w (s - a))) (Icc a (a + b)) := fun s hs =>
    congrArg F (hr hs)
  have hFy : ContinuousOn (fun s => F (y s)) (Icc 0 (a + b)) := hcont (hz.2.1.congr hF1)
    ((hw.2.1.comp (continuous_id.sub continuous_const).continuousOn hmaps).congr hF2)
  refine ⟨hy1, hFy, fun t ht => ?_⟩
  have hy0 : y 0 = z 0 := hl ⟨le_rfl, ha⟩
  rcases le_or_gt t a with h | h
  · -- before the joint the run is the first one
    have hsub : uIcc 0 t ⊆ Icc 0 a := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl h
    rw [hl ⟨ht.1, h⟩, hy0, intervalIntegral.integral_congr (hF1.mono hsub)]
    exact hz.2.2 t ⟨ht.1, h⟩
  · -- past it the integral splits at the joint
    have hint : ∀ c d, 0 ≤ c → c ≤ d → d ≤ a + b →
        IntervalIntegrable (fun s => F (y s)) volume c d := fun c d hc hcd hd => by
      refine (hFy.mono ?_).intervalIntegrable
      rw [uIcc_of_le hcd]
      exact Icc_subset_Icc hc hd
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 a le_rfl ha (by linarith))
      (hint a t ha h.le ht.2), hy0]
    have h1 : (∫ s in (0:ℝ)..a, F (y s)) = ∫ s in (0:ℝ)..a, F (z s) := by
      refine intervalIntegral.integral_congr (hF1.mono ?_)
      rw [uIcc_of_le ha]
    have h2 : (∫ s in a..t, F (y s)) = ∫ s in (0:ℝ)..(t - a), F (w s) := by
      have : (∫ s in a..t, F (y s)) = ∫ s in a..t, F (w (s - a)) := by
        refine intervalIntegral.integral_congr (hF2.mono ?_)
        rw [uIcc_of_le h.le]
        exact Icc_subset_Icc le_rfl ht.2
      rw [this, intervalIntegral.integral_comp_sub_right (fun s => F (w s)) a, sub_self]
    have htb : t - a ∈ Icc 0 b := ⟨by linarith, by linarith [ht.2]⟩
    rw [h1, h2, hr ⟨h.le, ht.2⟩, ← add_assoc, ← hz.2.2 a ⟨ha, le_rfl⟩, ← hzw]
    exact hw.2.2 _ htb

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

/-- A step whose sets pass the regularity check has a run from every state of its start set, and
the run ends in the step's end set. -/
private theorem aux_stepRun {p : ℕ} {g : Fin (n + m) → DynExpr 𝕋} {sys : NonlinearSys (n + m) e}
    (hg : ∀ z v, sys.f z v = fun i => (g i).eval z v)
    {fm : NonlinearSys.FloatHessModel 𝕋 (n + m) e} (hfm : fm.Encloses sys)
    {U : Zonotope (Vec 𝕋 e)} {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋} {fuel : ℕ}
    {step : NonlinearSys.LinearStep} {R : Zonotope (Vec 𝕋 (n + m))} {err : Vec 𝕋 (n + m)}
    {S : Zonotope (Vec 𝕋 (n + m)) × Zonotope (Vec 𝕋 (n + m)) × Vec 𝕋 (n + m)}
    (hS : S ∈ fm.linReachLoopFloat U options enlarge fuel R err none step)
    (hreg : NeurNetContrSys.step_regular p g (S.1.reduce options.ρ).materialise.interval
      U.interval = true)
    {v : Vec ℝ e} (hv : v ∈ U.toSet) {z₀ : Vec ℝ (n + m)} (hz₀ : z₀ ∈ R.toSet) : -- --- CONCL ---
    0 < toReal options.Δt ∧ ∃ z : ℝ → Vec ℝ (n + m), z 0 = z₀ ∧
      aux_IsRun (fun y => sys.f y v) (toReal options.Δt) z ∧
      z (toReal options.Δt) ∈ (S.2.1.reduce options.ρ).materialise.toSet := by -- --- PROOF ---
  obtain ⟨hΔt, hout⟩ := hfm.linReachLoopFloat_outer_of_le S.1 S.2.1 S.2.2 hS
  refine ⟨hΔt, ?_⟩
  set F : Vec ℝ (n + m) → Vec ℝ (n + m) := fun y => sys.f y v with hF
  set I := (S.1.reduce options.ρ).materialise.interval with hI
  -- 1. a run of the field on `[0, τ]` is a trajectory, so it is in the step's sets
  have henc : ∀ (z : ℝ → Vec ℝ (n + m)) (τ : ℝ), 0 ≤ τ → τ ≤ toReal options.Δt → z 0 = z₀ →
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
  simp only [NeurNetContrSys.step_regular, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at hreg
  obtain ⟨hwide, hchk⟩ := hreg
  set δ : 𝕋 := half^[10] one
  set B : Interval (Vec 𝕋 (n + m)) := ⟨fun i => subDown (I.inf i) δ, fun i => addUp (I.sup i) δ⟩
  set lo : Vec ℝ (n + m) := fun i => toReal (B.inf i)
  set hi : Vec ℝ (n + m) := fun i => toReal (B.sup i)
  have hin : ∀ y ∈ I.toSet, ∀ i, y i ∈ Ioo (lo i) (hi i) := by
    intro y hy i
    have hy' := Interval.mem_vec_iff.mp hy i
    have h1 : toReal (B.inf i) < toReal (I.inf i) := by
      simp only [← ToRat.toReal_toRat]
      exact_mod_cast (hwide i).1
    have h2 : toReal (I.sup i) < toReal (B.sup i) := by
      simp only [← ToRat.toReal_toRat]
      exact_mod_cast (hwide i).2
    exact ⟨h1.trans_le hy'.1, hy'.2.trans_lt h2⟩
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
  refine ⟨z, hz0, hrun, ?_⟩
  rw [Zonotope.materialise_eq]
  exact Zonotope.reduce_outer S.2.1 options.ρ ((henc z _ hΔt.le le_rfl hz0 hrun).2 rfl)

/-- A period of the certificate is a run of the augmented plant: up to the violating step end, or
to the period's end. -/
private theorem aux_periodRun {p : ℕ} {g : Fin (n + m) → DynExpr 𝕋} {sys : NonlinearSys (n + m) e}
    (hg : ∀ z v, sys.f z v = fun i => (g i).eval z v)
    {fm : NonlinearSys.FloatHessModel 𝕋 (n + m) e} (hfm : fm.Encloses sys)
    {U : Zonotope (Vec 𝕋 e)} {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋} {fuel : ℕ}
    {step : NonlinearSys.LinearStep} {specs : List (NeurNetContrSys.VerifySpec 𝕋 n)}
    {v : Vec ℝ e} (hv : v ∈ U.toSet) : -- --- CONCL ---
    ∀ (Δts : List 𝕋) (R : Zonotope (Vec 𝕋 (n + m))) (err : Vec 𝕋 (n + m)) (t : ℚ)
      (res : ℚ ⊕ Zonotope (Vec 𝕋 n) × ℚ),
      NeurNetContrSys.step_period p g fm U options enlarge fuel step specs Δts R err t = some res →
      (∀ Δt ∈ Δts, 0 < toReal Δt) →
      ∀ z₀ ∈ R.toSet, ∃ (T : ℝ) (z : ℝ → Vec ℝ (n + m)), z 0 = z₀ ∧ 0 ≤ T ∧
        aux_IsRun (fun y => sys.f y v) T z ∧
        match res with
        | .inl t' => (t' : ℝ) = t + T ∧ 0 < T ∧ T ≤ (Δts.map toReal).sum ∧
            ∃ I : Interval (Vec 𝕋 n), (fun i => z T (Fin.castAdd m i)) ∈ I.toSet ∧
              ∃ s ∈ specs, NeurNetContrSys.step_violates s t' I = true
        | .inr (X', t') => (t' : ℝ) = t + T ∧ T = (Δts.map toReal).sum ∧
            (fun i => z T (Fin.castAdd m i)) ∈ X'.toSet := by -- --- PROOF ---
  intro Δts
  induction Δts with
  | nil =>
    intro R err t res h _ z₀ hz₀
    simp only [NeurNetContrSys.step_period, Option.some.injEq] at h
    subst h
    refine ⟨0, fun _ => z₀, rfl, le_rfl, ⟨continuousOn_const, continuousOn_const, fun s hs => ?_⟩,
      by simp, by simp, ?_⟩
    · rw [le_antisymm hs.2 hs.1, intervalIntegral.integral_same, add_zero]
    rw [Zonotope.materialise_eq]
    exact Zonotope.project_outer R (Fin.castAdd m) ⟨_, hz₀, rfl⟩
  | cons Δt Δts ih =>
    intro R err t res h hpos z₀ hz₀
    simp only [NeurNetContrSys.step_period, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨S, hS, h⟩ := h
    split at h
    swap
    · exact absurd h (by simp)
    rename_i hreg
    -- the first step, from the start state
    obtain ⟨hΔt, z, hz0, hrun, hend⟩ := aux_stepRun hg hfm hS hreg hv hz₀
    change 0 < toReal Δt at hΔt
    change aux_IsRun _ (toReal Δt) z at hrun
    change z (toReal Δt) ∈ _ at hend
    have hcast : ((t + ToRat.toRat Δt : ℚ) : ℝ) = t + toReal Δt := by
      push_cast [ToRat.toReal_toRat]
      rfl
    have hpos' : ∀ d ∈ Δts, 0 < toReal d := fun d hd => hpos d (List.mem_cons_of_mem _ hd)
    have hnn : 0 ≤ (Δts.map toReal).sum := List.sum_nonneg fun a ha => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
      exact (hpos' d hd).le
    split at h
    · -- the step's end violates
      rename_i hviol
      obtain ⟨s, hs, hsv⟩ := List.any_eq_true.1 hviol
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨toReal Δt, z, hz0, hΔt.le, hrun, hcast, hΔt, ?_, _, ?_, s, hs, hsv⟩
      · simp only [List.map_cons, List.sum_cons]
        linarith
      · refine Zonotope.interval_contains _ ?_
        rw [Zonotope.materialise_eq]
        exact Zonotope.project_outer _ (Fin.castAdd m) ⟨_, hend, rfl⟩
    · -- the rest of the period, from the end of the first step
      obtain ⟨T, w, hw0, hT, hwrun, hres⟩ := ih _ _ _ _ h hpos' _ hend
      have hglue := aux_glue hΔt.le hT hrun hwrun hw0
      have hstart : (if (0 : ℝ) ≤ toReal Δt then z 0 else w (0 - toReal Δt)) = z₀ := by
        rw [if_pos hΔt.le, hz0]
      have hlast : (if toReal Δt + T ≤ toReal Δt then z (toReal Δt + T)
          else w (toReal Δt + T - toReal Δt)) = w T := by
        split
        · rename_i hle
          have hT0 : T = 0 := le_antisymm (by linarith) hT
          rw [hT0, add_zero, hw0]
        · rw [add_sub_cancel_left]
      -- the glued run is the period's, its end the second run's
      refine ⟨toReal Δt + T, _, hstart, by positivity, hglue, ?_⟩
      cases res with
      | inl t' =>
        obtain ⟨h1, h2, h3, I, hI, hsv⟩ := hres
        refine ⟨by rw [h1, hcast]; ring, by linarith, ?_, I, ?_, hsv⟩
        · simp only [List.map_cons, List.sum_cons]
          linarith
        · simpa only [hlast] using hI
      | inr r =>
        obtain ⟨h1, h2, h3⟩ := hres
        refine ⟨by rw [h1, hcast]; ring, ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons, h2]
        · simpa only [hlast] using h3

/-- A box that violates `s` at `t`: `t` is in the window, and no state of the box satisfies `s`. -/
private theorem aux_violates {s : NeurNetContrSys.VerifySpec 𝕋 n} {t : ℚ}
    {I : Interval (Vec 𝕋 n)} (h : NeurNetContrSys.step_violates s t I = true) {x : Vec ℝ n}
    (hx : x ∈ I.toSet) : -- --- CONCL ---
    (∀ a b, s.window = some (a, b) → (t : ℝ) ∈ Icc (a : ℝ) b) ∧
      ¬ s.spec.Holds {x} := by -- --- PROOF ---
  simp only [NeurNetContrSys.step_violates, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hwin, hI, hb, hbe⟩, hrows⟩ := h
  refine ⟨fun a b hab => ?_, fun hholds => ?_⟩
  · have := hwin (a, b) hab
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hreal : ∀ y : 𝕋, (ToRat.toRat y : ℚ) = 0 → toReal y = 0 := fun y hy => by
    rw [← ToRat.toReal_toRat, hy, Rat.cast_zero]
  set P := s.spec.set with hP
  have herr : P.IsErrFree := ⟨fun j => ⟨hreal _ (hI j).1, hreal _ (hI j).2⟩,
    fun i => hreal _ (hb i), fun i => hreal _ (hbe i)⟩
  -- the row `i` at `x`, between the ends over the box
  have hxI := Interval.mem_vec_iff.mp hx
  have hterm : ∀ i j,
      ((min ((ToRat.toRat (P.A i j) : ℚ) * ToRat.toRat (I.inf j))
          (ToRat.toRat (P.A i j) * ToRat.toRat (I.sup j)) : ℚ) : ℝ) ≤ toRealMat P.A i j * x j ∧
        toRealMat P.A i j * x j ≤
          ((max ((ToRat.toRat (P.A i j) : ℚ) * ToRat.toRat (I.inf j))
            (ToRat.toRat (P.A i j) * ToRat.toRat (I.sup j)) : ℚ) : ℝ) := by
    intro i j
    have ha : toRealMat P.A i j = toReal (P.A i j) := rfl
    push_cast [ToRat.toReal_toRat]
    rw [ha]
    rcases le_total 0 (toReal (P.A i j)) with hs | hs
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hxI j).1 hs),
        (mul_le_mul_of_nonneg_left (hxI j).2 hs).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hxI j).2 hs),
        (mul_le_mul_of_nonpos_left (hxI j).1 hs).trans (le_max_left _ _)⟩
  have hrow : ∀ i, (toRealMat P.A *ᵥ x) i = ∑ j, toRealMat P.A i j * x j := fun _ => rfl
  -- out of a safe set: one row fails on the whole box
  have hout : (∃ i, (ToRat.toRat (P.b i) : ℚ) < ∑ j, min
        ((ToRat.toRat (P.A i j) : ℚ) * ToRat.toRat (I.inf j))
        (ToRat.toRat (P.A i j) * ToRat.toRat (I.sup j))) → x ∉ P.toSet := by
    rintro ⟨i, hi⟩ hmem
    have h1 := ((HPolytope.mem_toSet_iff herr).1 hmem).1 i
    have h2 := (Rat.cast_lt (K := ℝ)).2 hi
    rw [ToRat.toReal_toRat, Rat.cast_sum] at h2
    rw [hrow] at h1
    exact absurd (h2.trans_le ((Finset.sum_le_sum fun j _ => (hterm i j).1).trans h1))
      (lt_irrefl _)
  unfold Specification.Holds at hholds
  cases hk : s.spec.kind <;> simp only [hk, decide_eq_true_eq] at hholds hrows
  · exact hout hrows (hholds rfl)
  · -- in an unsafe set: every row holds on the whole box, and there are no equalities
    refine Set.disjoint_left.1 hholds rfl ((HPolytope.mem_toSet_iff herr).2 ⟨fun i => ?_,
      fun i => absurd i.isLt (by omega)⟩)
    have h2 := (Rat.cast_le (K := ℝ)).2 (hrows.2 i)
    rw [ToRat.toReal_toRat, Rat.cast_sum] at h2
    rw [hrow]
    exact (Finset.sum_le_sum fun j _ => (hterm i j).2).trans h2
  · exact hout hrows (hholds rfl)

omit [ToRat 𝕋] in
/-- A run of the augmented plant from `[x₀; a₀]` is one of the plant under the held `a₀`. -/
private theorem aux_plantRun {M : ℕ} (sys : NeurNetContrSys (NonlinearSys n M) 𝒵[𝕋] n)
    {v : Vec ℝ sys.nExt} {x₀ : Vec ℝ n} {a₀ : Vec ℝ sys.m} {T : ℝ} {z : ℝ → Vec ℝ (n + sys.m)}
    (h : aux_IsRun (fun y => sys.augmentNonlin.f y v) T z)
    (hz : z 0 = Fin.append x₀ a₀) : -- --- CONCL ---
    aux_IsRun (fun y => sys.plant.f y (joinInput sys.hm a₀ v)) T
      (fun s i => z s (Fin.castAdd sys.m i)) := by -- --- PROOF ---
  set F := fun y => sys.augmentNonlin.f y v with hF
  -- a component of the integral is the integral of the component
  have hcomp : ∀ t ∈ Icc 0 T, ∀ k, z t k = z 0 k + ∫ s in (0:ℝ)..t, F (z s) k := by
    intro t ht k
    have hint : IntervalIntegrable (fun s => F (z s)) volume 0 t := by
      refine (h.2.1.mono ?_).intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + sys.m) => ℝ)
      k).intervalIntegral_comp_comm hint
    simp only [ContinuousLinearMap.proj_apply] at hproj
    rw [hproj]
    exact congrFun (h.2.2 t ht) k
  -- the held input does not move
  have ha : ∀ t ∈ Icc 0 T, (fun j => z t (Fin.natAdd n j)) = a₀ := by
    intro t ht
    funext j
    rw [hcomp t ht, hz]
    simp [hF, NeurNetContrSys.augmentNonlin]
  have hfield : EqOn (fun s => sys.plant.f (fun i => z s (Fin.castAdd sys.m i))
      (joinInput sys.hm a₀ v)) (fun s i => F (z s) (Fin.castAdd sys.m i)) (Icc 0 T) := by
    intro s hs
    funext i
    simp only [hF, NeurNetContrSys.augmentNonlin, Fin.append_left, ha s hs]
  -- the plant's components of a continuous run are continuous
  have hpr : ∀ g : ℝ → Vec ℝ (n + sys.m), ContinuousOn g (Icc 0 T) →
      ContinuousOn (fun s i => g s (Fin.castAdd sys.m i)) (Icc 0 T) := fun g hg =>
    continuousOn_pi.2 fun i => (continuousOn_pi.1 hg) (Fin.castAdd sys.m i)
  have hcont := (hpr _ h.2.1).congr hfield
  refine ⟨hpr _ h.1, hcont, fun t ht => ?_⟩
  have hsub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  funext i
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ)
    i).intervalIntegral_comp_comm ((hcont.mono hsub).intervalIntegrable (μ := volume))
  simp only [ContinuousLinearMap.proj_apply] at hproj
  rw [Pi.add_apply, ← hproj]
  change z t (Fin.castAdd sys.m i) = z 0 (Fin.castAdd sys.m i)
    + ∫ s in (0:ℝ)..t, sys.plant.f (fun k => z s (Fin.castAdd sys.m k)) (joinInput sys.hm a₀ v) i
  rw [hcomp t ht,
    intervalIntegral.integral_congr fun s hs => congrFun (hfield (hsub hs)) i]

/-- The periods of the certificate from the `i₀`-th on are a run of the closed loop from every
state of their start set, to a violating step end. -/
private theorem aux_periodsRun {M : ℕ} (sys : NeurNetContrSys (NonlinearSys n M) 𝒵[𝕋] n) {p : ℕ}
    {g : Fin (n + sys.m) → DynExpr 𝕋} (hg : ∀ z v, sys.augmentNonlin.f z v =
      fun i => (g i).eval z v)
    {fm : NonlinearSys.FloatHessModel 𝕋 (n + sys.m) sys.nExt} (hfm : fm.Encloses sys.augmentNonlin)
    {N : ControlNet 𝕋 n sys.m} {U : Zonotope (Vec 𝕋 sys.nExt)}
    {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋} {fuel : ℕ}
    {step : NonlinearSys.LinearStep} {specs : List (NeurNetContrSys.VerifySpec 𝕋 n)}
    {v : Vec ℝ sys.nExt} (hv : v ∈ U.toSet) {dt tFinal : ℚ} (hdt : 0 < dt) : -- --- CONCL ---
    ∀ (Δtss : List (List 𝕋)) (i₀ : ℕ) (X : Zonotope (Vec 𝕋 n)) (tv : ℚ),
      (∀ (i : ℕ) (hi : i < Δtss.length), ((i₀ + i : ℕ) : ℚ) * dt < tFinal ∧
        (Δtss[i].map ToRat.toRat).sum = min dt (tFinal - ((i₀ + i : ℕ) : ℚ) * dt)) →
      (∀ δ ∈ Δtss, ∀ d ∈ δ, 0 < toReal d) →
      NeurNetContrSys.step_periods p g fm N U options enlarge fuel step specs Δtss X
        ((i₀ : ℚ) * dt) = some tv →
      ∀ x₀ ∈ X.toSet, ∃ (T : ℝ) (x : ℝ → Vec ℝ n), x 0 = x₀ ∧ 0 < T ∧
        (tv : ℝ) = i₀ * (dt : ℝ) + T ∧ tv ≤ tFinal ∧
        (∀ j : ℕ, (j : ℝ) * dt < T →
          aux_IsRun (fun y => sys.plant.f y (joinInput sys.hm (N.eval (x (j * (dt : ℝ)))) v))
            (min (dt : ℝ) (T - j * dt)) (fun s => x (j * (dt : ℝ) + s))) ∧
        ∃ I : Interval (Vec 𝕋 n), x T ∈ I.toSet ∧
          ∃ s ∈ specs, NeurNetContrSys.step_violates s tv I = true := by -- --- PROOF ---
  have hdtR : (0 : ℝ) < dt := by exact_mod_cast hdt
  intro Δtss
  induction Δtss with
  | nil =>
    intro i₀ X tv _ _ h
    exact absurd h (by simp [NeurNetContrSys.step_periods])
  | cons Δts Δtss ih =>
    intro i₀ X tv hgrid hpos h x₀ hx₀
    simp only [NeurNetContrSys.step_periods, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨J, hJ, res, hres, h⟩ := h
    -- the period is a run of the augmented plant, from the state and the network's value there
    have hz₀ := NeurNetContrSys.joint_mem N.enclose_tracks X J hJ x₀ hx₀
    obtain ⟨T, z, hz, hT, hrun, hcase⟩ := aux_periodRun hg hfm hv Δts J _ _ res hres
      (hpos Δts List.mem_cons_self) _ hz₀
    have hplant := aux_plantRun sys hrun hz
    set y : ℝ → Vec ℝ n := fun s i => z s (Fin.castAdd sys.m i) with hy
    have hy0 : y 0 = x₀ := by
      funext i
      simp only [hy, hz, Fin.append_left]
    obtain ⟨hlt, hsum⟩ := hgrid 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hlt hsum
    -- the sum of the period's steps, in ℝ
    have hsumR : (Δts.map toReal).sum = min (dt : ℝ) (tFinal - i₀ * dt) := by
      have h1 : (Δts.map toReal).sum = (((Δts.map ToRat.toRat).sum : ℚ) : ℝ) := by
        rw [Rat.cast_list_sum, List.map_map]
        simp [Function.comp_def, ToRat.toReal_toRat]
      rw [h1, hsum]
      push_cast
      rfl
    cases res with
    | inl t' =>
      -- the violation is in this period
      obtain ⟨ht, hT0, hTle, hI⟩ := hcase
      simp only [Option.some.injEq] at h
      subst h
      have hTmin := hTle.trans_eq hsumR
      have hTdt : T ≤ dt := hTmin.trans (min_le_left _ _)
      have htR : (t' : ℝ) = i₀ * (dt : ℝ) + T := by
        rw [ht]
        push_cast
        rfl
      refine ⟨T, y, hy0, hT0, htR, ?_, fun j hj => ?_, hI⟩
      · have := hTmin.trans (min_le_right _ _)
        exact_mod_cast (show (t' : ℝ) ≤ tFinal by linarith)
      · have hj0 : j = 0 := by
          by_contra hne
          have : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
          nlinarith
        subst hj0
        simpa [hy0, min_eq_right hTdt] using hplant
    | inr r =>
      -- the later periods, from the plant's set at this one's end
      obtain ⟨X', t'⟩ := r
      obtain ⟨ht, hTsum, hX'⟩ := hcase
      have hTmin : T = min (dt : ℝ) (tFinal - i₀ * dt) := hTsum.trans hsumR
      have hne : Δtss ≠ [] := fun h0 => by
        subst h0
        simp [NeurNetContrSys.step_periods] at h
      -- there is a next period, so this one is whole
      have hnext := (hgrid 1 (by
        have := List.length_pos_iff.2 hne
        simpa using this)).1
      have hnextR : ((i₀ : ℝ) + 1) * dt < tFinal := by exact_mod_cast hnext
      have hTdt : T = dt := by
        rw [hTmin]
        exact min_eq_left (by linarith)
      have ht' : t' = ((i₀ + 1 : ℕ) : ℚ) * dt := by
        have : (t' : ℝ) = (((i₀ + 1 : ℕ) : ℚ) * dt : ℚ) := by
          rw [ht, hTdt]
          push_cast
          ring
        exact_mod_cast this
      -- the later periods are a run from the end of this one, by induction
      change NeurNetContrSys.step_periods p g fm N U options enlarge fuel step specs Δtss X' t'
        = some tv at h
      rw [ht'] at h
      obtain ⟨T', x', hx0, hT', htv, hle, hflow, hI⟩ := ih (i₀ + 1) X' tv (fun i hi => by
          have := hgrid (i + 1) (by simpa using hi)
          rw [show i₀ + (i + 1) = i₀ + 1 + i by omega] at this
          simpa only [List.getElem_cons_succ] using this)
        (fun δ hδ => hpos δ (List.mem_cons_of_mem _ hδ)) h _ hX'
      -- the two runs, one after the other
      set x : ℝ → Vec ℝ n := fun s => if s < dt then y s else x' (s - dt) with hx
      have hjoin : x' 0 = y dt := by rw [hx0, ← hTdt]
      have hlate : ∀ s, (dt : ℝ) ≤ s → x s = x' (s - dt) := fun s hs => if_neg (not_lt.2 hs)
      have hx00 : x 0 = x₀ := by simp only [hx, if_pos hdtR, hy0]
      refine ⟨dt + T', x, hx00, by positivity, ?_, hle, fun j hj => ?_, ?_⟩
      · rw [htv]
        push_cast
        ring
      -- the first period is this one's run, every later one a run of the rest
      · cases j with
        | zero =>
          have heq : EqOn x y (Icc 0 (dt : ℝ)) := fun s hs => by
            rcases hs.2.lt_or_eq with h1 | h1
            · exact if_pos h1
            · rw [hlate s h1.ge, h1, sub_self, hjoin]
          simp only [Nat.cast_zero, zero_mul, zero_add, sub_zero, hx00]
          rw [min_eq_left (by linarith : (dt : ℝ) ≤ dt + T')]
          rw [hTdt] at hplant
          exact aux_congr hplant heq
        | succ j =>
          -- a later period starts past `dt`, where the run is the rest's, shifted
          push_cast at hj ⊢
          have hj' : (j : ℝ) * dt < T' := by linarith
          have hshift : ∀ s, 0 ≤ s → x (((j : ℝ) + 1) * dt + s) = x' (j * (dt : ℝ) + s) := by
            intro s hs
            have h0 : (0 : ℝ) ≤ j * (dt : ℝ) := by positivity
            rw [hlate _ (by nlinarith)]
            congr 1
            ring
          have h0 := hshift 0 le_rfl
          rw [add_zero, add_zero] at h0
          rw [h0, show (dt : ℝ) + T' - ((j : ℝ) + 1) * dt = T' - j * dt by ring]
          exact aux_congr (hflow j hj') fun s hs => hshift s hs.1
      · rw [hlate _ (by linarith), add_sub_cancel_left]
        exact hI


-- =======================================  MAIN THEOREM  ======================================= --

theorem NeurNetContrSys.falsifyTreesFloat_sound {M : ℕ}
    (sys : NeurNetContrSys (NonlinearSys n M) 𝒵[𝕋] n) {p : ℕ} {f : Fin n → DynExpr 𝕋}
    (hf : ∀ x u, sys.plant.f x u = fun i => (f i).eval x u) {N : ControlNet 𝕋 n sys.m}
    {x₀ : Vec 𝕋 n} {u : Vec 𝕋 sys.nExt} {options : LinearSys.ReachFloatOptions 𝕋} {dt tFinal : ℚ}
    (hdt : sys.dt = dt) {Δts last : List 𝕋} {enlarge : 𝕋} {fuel : ℕ}
    {step : NonlinearSys.LinearStep}
    {specs : List (NeurNetContrSys.VerifySpec 𝕋 n)} : -- --- CONCL ---
    ∀ t ∈ NeurNetContrSys.falsifyTreesFloat p f N x₀ u options dt tFinal Δts last enlarge fuel step
      specs,
    0 < t ∧ t ≤ tFinal ∧ ∃ x : ℝ → Vec ℝ n, x 0 = (fun i => toReal (x₀ i)) ∧
      sys.IsTrajectoryTo N.eval t (Interval.point x₀).zonotope {fun i => toReal (u i)} univ x
        (fun _ i => toReal (u i)) (fun _ i => i.elim0) ∧
      ∃ s ∈ specs, (∀ a b, s.window = some (a, b) → (t : ℝ) ∈ Icc (a : ℝ) b) ∧
        ¬ s.spec.Holds {x t} := by -- --- PROOF ---
  intro t h
  -- the certificate's periods, every step of positive size
  simp only [NeurNetContrSys.falsifyTreesFloat, Option.mem_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at h
  obtain ⟨Δtss, hps, h⟩ := h
  split at h
  · exact absurd h (by simp)
  rename_i hsteps
  obtain ⟨hdt0, -, hspec⟩ := Reach.periods_spec Δtss hps
  have hpos : ∀ δ ∈ Δtss, ∀ d ∈ δ, 0 < toReal d := fun δ hδ d hd => by
    simp only [Bool.not_eq_true, Bool.not_eq_false', List.all_eq_true,
      decide_eq_true_eq] at hsteps
    rw [← ToRat.toReal_toRat]
    exact_mod_cast hsteps δ hδ d hd
  -- the run from the start state, under the input held
  set v : Vec ℝ sys.nExt := fun i => toReal (u i) with hv
  have hpoint : ∀ {k : ℕ} (a : Vec 𝕋 k),
      (fun i => toReal (a i)) ∈ (Interval.point a).zonotope.toSet := fun a =>
    Interval.zonotope_contains _ (Interval.mem_vec_iff.mpr fun _ => ⟨le_rfl, le_rfl⟩)
  obtain ⟨T, x, hx0, hT, htv, hle, hflow, I, hI, s, hs, hviol⟩ :=
    aux_periodsRun sys (sys.augmentTree_eval hf)
      (NonlinearSys.dynModelFloat_encloses (sys.augmentTree_eval hf)) (hpoint u) hdt0 Δtss 0 _ t
      (fun i hi => by
        have := hspec i hi
        exact ⟨by simpa using this.1, by simpa using this.2.2⟩)
      hpos (by simpa using h) _ (hpoint x₀)
  -- the returned time is the run's, and the box violates there
  have htT : (t : ℝ) = T := by simpa using htv
  obtain ⟨hwin, hnot⟩ := aux_violates hviol hI
  refine ⟨by exact_mod_cast (htT ▸ hT : (0 : ℝ) < t), hle, x, hx0, ?_, s, hs, hwin,
    by rw [htT]; exact hnot⟩
  refine ⟨hx0 ▸ hpoint x₀, fun i hi => ?_⟩
  have hdtR : (sys.dt : ℝ) = (dt : ℝ) := by rw [hdt]
  rw [htT, hdtR] at hi ⊢
  -- the run of the period is a trajectory of the plant under the held network value
  have hrun := hflow i hi
  set a := N.eval (x (i * (dt : ℝ))) with ha
  refine ⟨?_, fun _ _ => mem_univ _⟩
  exact
    { init := mem_univ _
      input := fun _ _ => ⟨a, rfl, v, rfl, rfl⟩
      meas := hrun.2.1.aestronglyMeasurable measurableSet_Icc
      integrable := fun τ hτ => (hrun.2.1.mono (by
        rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable
      cont := hrun.1
      flow := hrun.2.2
      output := fun _ _ => rfl }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
