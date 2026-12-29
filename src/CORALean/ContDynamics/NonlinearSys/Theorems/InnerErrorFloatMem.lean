module

public import CORALean.ContDynamics.NonlinearSys.Operations.InnerErrorFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.AbstrErrAdaptiveFloatMem
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses
public import CORALean.ContDynamics.NonlinearSys.Theorems.ExistsRunOfRegular
public import CORALean.ContDynamics.NonlinearSys.Theorems.FloatModelEnclosesBaseMem
public import CORALean.ContDynamics.NonlinearSys.Theorems.IsTrajectoryOfHasDerivWithinAt
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachLoopFloatOuter
public import CORALean.ContDynamics.NonlinearSys.Theorems.OneStepFloatOuter
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.ContSet.Zonotope.Float.Theorems.ToSetPoint
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

/-!
# The runs of an inner step exist and stay near the linearization

What [1, Prop. 1] needs of a step, from `innerErrorFloat`: from every state of the box `X` a run
under the constant input exists over the step, inside a box where the field is Lipschitz, and every
run ends in `e^{AΔt}(x(0) - xs) + Z`. The run without the first term, `x(t) - e^{At}(x(0) - xs)`, is
a run of the linearized system from `xs`, whose input `f(x, u) - A(x - xs)` lies in the input of the
linear step since the outer step holds `x`; so `oneStepFloat_outer` puts its end into `Z`.

## Inputs
* `p` – depth of the elementary functions
* `g` – trees of the system
* `sys` – system
* `u` – constant input
* `options` – options of the linear step
* `enlarge` – enlargement of the error
* `fuel` – iteration bound
* `X` – box of the start set
* `abstrerr` – the last step's abstraction error

## Hypotheses
* `hg` – the trees denote the system

## Conclusion
* the runs exist, on a region where the field is Lipschitz, and end near the linearization

## References

* [1] [M. Wetzlinger, A. Kulmburg and M. Althoff. "Inner Approximations of Reachable Sets for
      Nonlinear Systems using the Minkowski Difference". IEEE Control Systems Letters,
      2024.](../../../../../references/2024/wetzlinger-lcss-inner-minkowski-difference.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSetLike Set MeasureTheory Matrix NormedSpace
open scoped NNReal

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- The wider box holds the box in its interior. -/
private theorem aux_wider (I : Interval (Vec 𝕋 n)) (hI : ∀ i, toReal (I.inf i) ≤ toReal (I.sup i))
    (i : Fin n) : -- --- CONCL ---
    toReal ((NonlinearSys.step_innerWider I).inf i) < toReal (I.inf i) ∧
      toReal (I.sup i) < toReal ((NonlinearSys.step_innerWider I).sup i) := by -- --- PROOF ---
  have hit : ∀ (k : ℕ) (a : 𝕋), toReal (half^[k] a) = toReal a / 2 ^ k := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih => intro a; rw [Function.iterate_succ_apply, ih, toReal_half, pow_succ]; ring
  -- the margin is positive
  set w := addUp (half^[4] (subUp (I.sup i) (I.inf i))) (half^[40] (one : 𝕋)) with hw
  have hpos : 0 < toReal w := by
    have h1 := add_le_addUp (half^[4] (subUp (I.sup i) (I.inf i))) (half^[40] (one : 𝕋))
    have h2 := sub_le_subUp (I.sup i) (I.inf i)
    rw [hit, hit, toReal_one] at h1
    have h3 : 0 ≤ toReal (subUp (I.sup i) (I.inf i)) / 2 ^ 4 := by
      have := hI i
      exact div_nonneg (by linarith) (by positivity)
    have h4 : (0 : ℝ) < 1 / 2 ^ 40 := by positivity
    linarith
  have h1 := subDown_le_sub (I.inf i) w
  have h2 := add_le_addUp (I.sup i) w
  constructor
  · show toReal (subDown (I.inf i) w) < _
    linarith
  · show _ < toReal (addUp (I.sup i) w)
    linarith

/-- The run less its homogeneous part, `x(t) - e^{At}(x(0) - xs)`, moves at `A(z - xs)` plus
`f(x, u) - A(x - xs)`. -/
private theorem aux_deriv {A : Mat ℝ n n} {x : ℝ → Vec ℝ n} {v x₀ xs : Vec ℝ n}
    {S : Set ℝ} {t : ℝ} (h : HasDerivWithinAt x v S t) : -- --- CONCL ---
    HasDerivWithinAt (fun s => x s - exp (s • A) *ᵥ (x₀ - xs))
      (A *ᵥ (x t - exp (t • A) *ᵥ (x₀ - xs) - xs) + (v - A *ᵥ (x t - xs)))
      S t := by -- --- PROOF ---
  have h1 : HasDerivAt (fun s : ℝ => exp (s • A) *ᵥ (x₀ - xs))
      ((A * exp (t • A)) *ᵥ (x₀ - xs)) t := by
    have h2 : HasDerivAt (fun s : ℝ => exp (s • A)) (A * exp (t • A)) t :=
      hasDerivAt_exp_smul_const' A t
    -- `M ↦ M (x₀ - xs)` is linear
    let L : Mat ℝ n n →ₗ[ℝ] Vec ℝ n := (Matrix.mulVecBilin ℝ ℝ).flip (x₀ - xs)
    exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t h2
  refine (h.sub h1.hasDerivWithinAt).congr_deriv ?_
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec_sub]
  abel


/-- Two solutions from one point are one, if the field is Lipschitz on `W` and the first stays in
the interior of `W`. -/
private theorem aux_unique {F : Vec ℝ n → Vec ℝ n} {W : Set (Vec ℝ n)} {K : ℝ≥0}
    (hK : LipschitzOnWith K F W) {T : ℝ} {z x : ℝ → Vec ℝ n} (h0 : x 0 = z 0)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (F (z t)) (Icc 0 T) t)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t)) (Icc 0 T) t)
    (hzW : ∀ t ∈ Icc 0 T, z t ∈ interior W) : -- --- CONCL ---
    ∀ t ∈ Icc 0 T, x t = z t := by -- --- PROOF ---
  have hzc : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht).continuousWithinAt
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  -- the times where they agree are closed and go on to the right
  have hcl : IsClosed ({t | x t = z t} ∩ Icc 0 T) := by
    have h := (hxc.sub hzc).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (0 : Vec ℝ n)))
    have he : {t | x t = z t} ∩ Icc 0 T
        = Icc 0 T ∩ (fun t => x t - z t) ⁻¹' {(0 : Vec ℝ n)} := by
      ext t
      simp [sub_eq_zero, and_comm]
    rw [he]
    exact h
  refine fun t ht => hcl.Icc_subset_of_forall_mem_nhdsWithin h0 (fun t ⟨hteq, ht⟩ => ?_) ht
  have htI : t ∈ Icc 0 T := Ico_subset_Icc_self ht
  -- both stay in `W` for a while
  have hnear : ∀ y : ℝ → Vec ℝ n, ContinuousOn y (Icc 0 T) → y t ∈ interior W →
      ∀ᶠ s in nhdsWithin t (Icc 0 T), y s ∈ W := fun y hy hyt =>
    (hy t htI).eventually (mem_interior_iff_mem_nhds.mp hyt)
  have hev := (hnear x hxc (hteq ▸ hzW t htI)).and (hnear z hzc (hzW t htI))
  -- the end of the common stretch
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set b := min T (t + ε / 2) with hb
  have htb : t < b := lt_min ht.2 (by linarith)
  have hsub : ∀ s ∈ Ico t b, s ∈ Icc 0 T ∧ x s ∈ W ∧ z s ∈ W := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨ht.1.trans hs.1, hs.2.le.trans (min_le_left _ _)⟩
    refine ⟨hsT, hball ⟨?_, hsT⟩⟩
    have h1 : s < t + ε / 2 := hs.2.trans_le (min_le_right _ _)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
    linarith
  have hright : ∀ {y : ℝ → Vec ℝ n}, (∀ t ∈ Icc 0 T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t) →
      ∀ s ∈ Ico t b, HasDerivWithinAt y (F (y s)) (Ici s) s := fun hy s hs =>
    (hy s (hsub s hs).1).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (Icc_mem_nhdsGE (hs.2.trans_le (min_le_left _ _)))
      (Icc_subset_Icc_left (hsub s hs).1.1))
  -- there the solution is unique
  have hIcc : Icc t b ⊆ Icc 0 T := Icc_subset_Icc ht.1 (min_le_left _ _)
  have heq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => W)
    (fun _ _ => hK) (hxc.mono hIcc) (hright hx) (fun s hs => (hsub s hs).2.1)
    (hzc.mono hIcc) (hright hz) (fun s hs => (hsub s hs).2.2) hteq
  exact Filter.mem_of_superset (Icc_mem_nhdsGT htb) heq


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.innerErrorFloat_mem {p : ℕ} {g : Fin n → DynExpr 𝕋} {sys : NonlinearSys n m}
    (hg : ∀ z v, sys.f z v = fun i => (g i).eval z v) {u : Vec 𝕋 m}
    {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋} {fuel : ℕ} {X : Interval (Vec 𝕋 n)}
    {abstrerr : Vec 𝕋 n} : -- --- CONCL ---
    ∀ E ∈ NonlinearSys.innerErrorFloat p g u options enlarge fuel X abstrerr,
      0 < toReal options.Δt ∧
      (∃ (Ω : Set (Vec ℝ n)) (K : ℝ≥0), LipschitzOnWith K (fun x => sys.f x (toRealVec u)) Ω ∧
        ∀ x₀ ∈ X.toSet, ∃ x : ℝ → Vec ℝ n, x 0 = x₀ ∧ ∀ t ∈ Icc 0 (toReal options.Δt), x t ∈ Ω ∧
          HasDerivWithinAt x (sys.f (x t) (toRealVec u)) (Icc 0 (toReal options.Δt)) t) ∧
      ∀ x₀ ∈ X.toSet, ∀ x : ℝ → Vec ℝ n, x 0 = x₀ →
        (∀ t ∈ Icc 0 (toReal options.Δt),
          HasDerivWithinAt x (sys.f (x t) (toRealVec u)) (Icc 0 (toReal options.Δt)) t) →
        x (toReal options.Δt) - exp (toReal options.Δt • toRealMat E.1) *ᵥ (x₀ - toRealVec E.2.1)
          ∈ E.2.2.1.toSet := by -- --- PROOF ---
  intro E hE
  -- 1. the parts of the step
  simp only [NonlinearSys.innerErrorFloat, Option.mem_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Interval.materialise_eq,
    Interval.materialiseMat_eq, Zonotope.materialise_eq, Option.guard_eq_some'] at hE
  obtain ⟨S, hS, -, hreg, -, hD, Z, hZ, rfl⟩ := hE
  set fm := NonlinearSys.dynModelFloat p n m g with hfmdef
  have hfm : fm.Encloses sys := NonlinearSys.dynModelFloat_encloses hg
  set U := Zonotope.point u with hU
  set v : Vec ℝ m := toRealVec u with hv
  have hvU : v ∈ U.toSet := by rw [hU, Zonotope.toSet_point]; rfl
  set xs := (Interval.point (fm.linPointFloat options.Δt X.zonotope U).1).inf with hxs
  set A := (Interval.point (fm.linearizeFloat xs u).1).inf with hA
  set B := (Interval.point (fm.linearizeFloat xs u).2).inf with hB
  obtain ⟨hΔt, hout⟩ := hfm.linReachLoopFloat_outer S.1 S.2.1 S.2.2 hS
  set T := toReal options.Δt with hT
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hΔt.le⟩
  set F : Vec ℝ n → Vec ℝ n := fun y => sys.f y v with hF
  -- 2. a differentiable run is a trajectory, so it lies in the outer set
  have hin : ∀ (x : ℝ → Vec ℝ n), x 0 ∈ X.toSet →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t)) (Icc 0 T) t) →
      ContinuousOn (fun s => F (x s)) (Icc 0 T) → ∀ t ∈ Icc 0 T, x t ∈ S.1.toSet := by
    intro x hx0 hd hc
    refine (hout (NonlinearSys.IsTrajectory.of_hasDerivWithinAt (sys := sys) (S := ExactSet)
      (R₀ := X.zonotope.toSet) (U := U.toSet) (u := fun _ => v) (convex_Icc 0 T) h0T
      (Interval.zonotope_contains X hx0) (fun _ _ => hvU) hd fun t ht => ?_)).1
    exact (hc.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
  -- 3. from every state of the box a run exists, inside a box where the field is Lipschitz
  have hex : ∀ x₀ ∈ X.toSet, ∃ (K : ℝ≥0) (W : Set (Vec ℝ n)) (z : ℝ → Vec ℝ n),
      W = (NonlinearSys.step_innerWider (S.1.reduce options.ρ).interval).toSet ∧
      LipschitzOnWith K F W ∧ z 0 = x₀ ∧ ContinuousOn (fun s => F (z s)) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt z (F (z t)) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, z t ∈ interior W := by
    intro x₀ hx₀
    set I := (S.1.reduce options.ρ).interval with hI
    set W := NonlinearSys.step_innerWider I with hW
    -- the outer set is in its box
    have hSI : S.1.toSet ⊆ I.toSet := fun y hy => by
      exact Zonotope.interval_contains _ (Zonotope.reduce_outer S.1 options.ρ hy)
    -- it has a point, the start of the run of no length, so its box has its ends in order
    have hx₀S : x₀ ∈ S.1.toSet := by
      refine ((hfm.linReachLoopFloat_outer_of_le S.1 S.2.1 S.2.2 hS).2 le_rfl hΔt.le
        (x := fun _ => x₀) (u := fun _ => v) (y := fun _ => sys.g x₀ v)
        { init := Interval.zonotope_contains X hx₀
          input := fun _ _ => hvU
          meas := aestronglyMeasurable_const
          integrable := fun t ht => intervalIntegrable_const
          cont := continuousOn_const
          flow := fun t ht => by
            rw [le_antisymm ht.2 ht.1, intervalIntegral.integral_same, add_zero]
          output := fun _ _ => rfl }).1 0 ⟨le_rfl, le_rfl⟩
    have hwide := aux_wider I fun i => ((hSI hx₀S) i).1.trans ((hSI hx₀S) i).2
    -- the field is smooth on the wider box
    have hsmooth : ContDiffOn ℝ 1 F W.toSet := by
      have hFg : F = fun y i => (g i).eval y v := funext fun y => hg y v
      rw [hFg]
      refine contDiffOn_pi.2 fun i y hy => ContDiffAt.contDiffWithinAt ?_
      have hr := (DynExpr.isRegularCheck_sound (hreg i)).2 y hy v
        (Zonotope.interval_contains U hvU)
      exact (hr.contDiffAt (k := 1)).comp y (contDiffAt_id.prodMk contDiffAt_const)
    obtain ⟨K, hK⟩ := hsmooth.exists_lipschitzOnWith one_ne_zero (Interval.convex_toSet W)
      (Interval.isCompact_toSet W)
    obtain ⟨-, x, hx0, hc, hFc, heq, -⟩ := NonlinearSys.exists_run_of_regular hg hfm hS
      (by rw [hI, Zonotope.materialise_eq]) hwide
      hreg hvU (Interval.zonotope_contains X hx₀)
    -- its integral form gives the derivative
    have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t)) (Icc 0 T) t := by
      intro t ht
      haveI : Fact (t ∈ Icc 0 T) := ⟨ht⟩
      have hint : ContinuousOn (fun s => F (x s)) (uIcc 0 t) :=
        hFc.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)
      have h1 : HasDerivWithinAt (fun s => ∫ r in (0:ℝ)..s, F (x r)) (F (x t)) (Icc 0 T) t :=
        intervalIntegral.integral_hasDerivWithinAt_right hint.intervalIntegrable
          (hFc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hFc t ht)
      exact (h1.const_add (x 0)).congr (fun s hs => heq s hs) (heq t ht)
    refine ⟨K, W.toSet, x, rfl, hK, hx0, hFc, hd, fun t ht => ?_⟩
    -- the open box between the two is in the interior
    have h := hSI (hin x (by rw [hx0]; exact hx₀) hd hFc t ht)
    refine mem_interior.mpr ⟨Set.pi univ fun i => Ioo (toReal (W.inf i)) (toReal (W.sup i)),
      fun y hy i => ⟨(hy i trivial).1.le, (hy i trivial).2.le⟩,
      isOpen_set_pi finite_univ fun i _ => isOpen_Ioo, fun i _ =>
        ⟨(hwide i).1.trans_le (h i).1, (h i).2.trans_lt (hwide i).2⟩⟩
  refine ⟨hΔt, ?_, ?_⟩
  · by_cases hne : X.toSet.Nonempty
    swap
    · exact ⟨∅, 0, by simp, fun x₀ hx₀ => absurd ⟨x₀, hx₀⟩ hne⟩
    obtain ⟨x₁, hx₁⟩ := hne
    obtain ⟨K, W, -, hW, hK, -⟩ := hex x₁ hx₁
    refine ⟨W, K, hK, fun x₀ hx₀ => ?_⟩
    obtain ⟨-, W', z, hW', -, hz0, -, hzd, hzW⟩ := hex x₀ hx₀
    exact ⟨z, hz0, fun t ht => ⟨by rw [hW, ← hW']; exact interior_subset (hzW t ht), hzd t ht⟩⟩
  · -- 4. every run is that one, so it lies in the outer set
    intro x₀ hx₀ x hx0 hd
    obtain ⟨K, W, z, -, hK, hz0, hFz, hzd, hzW⟩ := hex x₀ hx₀
    have hxz := aux_unique hK (hx0.trans hz0.symm) hzd hd hzW
    have hFx : ContinuousOn (fun s => F (x s)) (Icc 0 T) :=
      hFz.congr fun t ht => by simp only [hxz t ht]
    have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hd t ht).continuousWithinAt
    have hS1 := hin x (by rw [hx0]; exact hx₀) hd hFx
    -- the run less its homogeneous part, a run of the linearized system from `xs`
    set y : ℝ → Vec ℝ n := fun s => x s - exp (s • toRealMat A) *ᵥ (x₀ - toRealVec xs) with hy
    set w : ℝ → Vec ℝ n := fun s => F (x s) - toRealMat A *ᵥ (x s - toRealVec xs) with hw
    let lin : NonlinearSys n n :=
      ⟨fun z r => toRealMat A *ᵥ (z - toRealVec xs) + r, 0, fun _ _ => 0⟩
    have hyd : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (lin.f (y t) (w t)) (Icc 0 T) t :=
      fun t ht => aux_deriv (hd t ht)
    have hyc : ContinuousOn y (Icc 0 T) := fun t ht => (hyd t ht).continuousWithinAt
    have hmul : Continuous fun z : Vec ℝ n => toRealMat A *ᵥ (z - toRealVec xs) :=
      (continuous_const.matrix_mulVec (continuous_id.sub continuous_const))
    have hfc : ContinuousOn (fun s => lin.f (y s) (w s)) (Icc 0 T) :=
      (hmul.comp_continuousOn hyc).add (hFx.sub (hmul.comp_continuousOn hxc))
    have traj : lin.IsTrajectory (S := ExactSet) (Icc 0 T) (Zonotope.point xs).toSet univ y w
        (fun t => lin.g (y t) (w t)) := by
      refine NonlinearSys.IsTrajectory.of_hasDerivWithinAt (S := ExactSet) (convex_Icc 0 T) h0T ?_
        (fun _ _ => mem_univ _) hyd fun t ht => ?_
      · -- it starts in the expansion point
        show y 0 ∈ (Zonotope.point xs).toSet
        rw [Zonotope.toSet_point, hy]
        simp [hx0]
      · exact (hfc.mono (by
          rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
    -- its input is the field at `xs` and the remainder over the outer set
    refine ((NonlinearSys.oneStepFloat_outer (sys := lin) _ _ hZ).2 traj fun t ht => ?_).2
    have hrem := hfm.abstrErrAdaptiveFloat_mem 2 A B xs S.1 U one 0 hD (hS1 t ht) hvU
    have hDs := ((Bool.and_eq_true _ _).mp hD).1
    have hbase := hfm.toEncloses.base_mem B xs (U := U) hDs hvU
    have hsum := Plus.plus_outer _ (fm.abstrErrAdaptiveFloat 2 A B xs S.1 U one 0)
      (Set.add_mem_add hbase hrem)
    refine Set.mem_of_eq_of_mem ?_ hsum
    refine (add_sub_cancel_left (toRealMat A *ᵥ (y t - toRealVec xs)) (w t)).trans ?_
    show F (x t) - toRealMat A *ᵥ (x t - toRealVec xs) = _
    simp only [hF]
    abel

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
