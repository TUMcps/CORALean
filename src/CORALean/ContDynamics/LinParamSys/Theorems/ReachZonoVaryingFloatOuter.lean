module

public import CORALean.ContDynamics.LinParamSys.Operations.ReachZonoVaryingFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.IsTrajectoryCanonical
public import CORALean.ContDynamics.LinParamSys.Theorems.IsTrajectoryExistsIntegralEqOfMeasurable
public import CORALean.ContDynamics.LinParamSys.Theorems.PeanoBakerInputMemInputSolutionZonoFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.ReachFloatOuter
public import CORALean.ContDynamics.LinParamSys.Theorems.ReachZonoOrderFloatSpec
public import CORALean.ContDynamics.LinParamSys.Theorems.LengthZonoStepsFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.ZonoStepsFloatOuter
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExistsMemExpMatZonoEnclosureOfRemainder
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExistsPeanoBakerExpansion
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.IntervalIntegrableMulVec
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.ToSetPoint

@[expose] public section

/-!
# `LinParamSys.reachZonoVaryingFloat` holds every run with varying parameters

A run takes a fresh `A(t)`, `B(t)` and input at every instant; its input `B u + c` lies in
`V = B U ⊕ c`, and it solves the integral equation at a measurable parameter with integrable
entries. The equation starts anew at every time, so a step from `t - Δt` to `t` is one from `0`: by
the Peano–Baker expansion a member of the matrix zonotope of the transition, applied to the state,
plus a member of the input solution. Both remainders are bounded at one box, the common part of the
box of `A` and of `1/Δt` times that of `Δt A`. The windows follow by `zonoStepsFloat_outer`.

## Inputs
* `sys` – system
* `c` – offset as a float vector
* `params` – reachability parameters with inputs
* `options` – reachability options

## Hypotheses
* `hc` – `c` is the system offset

## Conclusion
* the returned sets hold every varying-parameter run, at the end of its step and at every time of it
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float
open Matrix ContSet ContSetLike MeasureTheory FloatOps SoundFloatArithmetic Pointwise

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The box that holds `A(t)` and whose multiple by `r` is in the box of `r A`. -/
private theorem aux_box (Z : Zonotope (Mat 𝕋 n n)) {r : 𝕋} (hr : 0 < toReal r) : -- --- CONCL ---
    ∃ B : Real.Interval (Mat ℝ n n), (∀ M ∈ Z.toSet, M ∈ B.toSet) ∧
      ∀ M ∈ B.toSet, M ∈ Z.matInterval.toSet ∧
        toReal r • M ∈ (Zonotope.matSmul r r Z).matInterval.toSet := by -- --- PROOF ---
  set W := (Zonotope.matSmul r r Z).matInterval.nominal
  refine ⟨⟨fun i j => max (Z.matInterval.nominal.inf i j) ((toReal r)⁻¹ * W.inf i j),
    fun i j => min (Z.matInterval.nominal.sup i j) ((toReal r)⁻¹ * W.sup i j)⟩,
    fun M hM => ?_, fun M hM => ?_⟩
  · have h₁ := Real.Interval.mem_mat_iff.mp (Zonotope.matInterval_contains Z hM)
    have h₂ := Real.Interval.mem_mat_iff.mp (Zonotope.matInterval_contains _
      (Zonotope.matSmul_outer (cLo := r) (cHi := r) le_rfl le_rfl Z hM))
    refine Real.Interval.mem_mat_iff.mpr fun i j => ⟨max_le (h₁ i j).1 ?_, le_min (h₁ i j).2 ?_⟩
    · rw [inv_mul_le_iff₀ hr]; exact (h₂ i j).1
    · rw [le_inv_mul_iff₀ hr]; exact (h₂ i j).2
  · have h := Real.Interval.mem_mat_iff.mp hM
    refine ⟨Real.Interval.mem_mat_iff.mpr fun i j => ⟨(le_max_left _ _).trans (h i j).1,
      (h i j).2.trans (min_le_left _ _)⟩, Real.Interval.mem_mat_iff.mpr fun i j => ⟨?_, ?_⟩⟩
    · exact (inv_mul_le_iff₀ hr).mp ((le_max_right _ _).trans (h i j).1)
    · exact (le_inv_mul_iff₀ hr).mp ((h i j).2.trans (min_le_right _ _))

/-- A solution of the integral equation on `[0, t]`, `t ≤ Δt`: at the end of a step a member of the
transition plus one of the input solution, before it in the first window. -/
private theorem aux_step (sys : LinParamSys 𝕄𝒵[𝕋] n) {Â : ℝ → Mat ℝ n n} {u y : ℝ → Vec ℝ n}
    (hÂ : ∀ i j a b, IntervalIntegrable (fun s => Â s i j) volume a b)
    (hÂZ : ∀ s, Â s ∈ sys.A.toSet) (hu : ∀ a b, IntervalIntegrable u volume a b) {Δt : 𝕋} {η : ℕ}
    (hΔt : 0 < toReal Δt)
    (hε : toReal (MatExp.normUpperBound (Zonotope.matSmul Δt Δt sys.A).matInterval)
      / ((η : ℝ) + 2) ≤ 1 / 2)
    (hη : (LinParamSys.canonical (𝕄 := ℐ[𝕋]) sys.A.matInterval).IsOrderAdmissibleFloat Δt Δt η)
    {V : Zonotope (Vec 𝕋 n)} {t : ℝ} (ht0 : 0 ≤ t) (htr : t ≤ toReal Δt)
    (huV : ∀ s ∈ Set.Icc 0 t, u s ∈ V.toSet) (hyc : ContinuousOn y (Set.Icc 0 t))
    (hy : ∀ s ∈ Set.Icc 0 t, y s = y 0 + ∫ σ in (0:ℝ)..s, (Â σ *ᵥ y σ + u σ)) : -- --- CONCL ---
    (t = toReal Δt → ∃ Φ ∈ (MatExp.expMatZonoEnclosure (Zonotope.matSmul Δt Δt sys.A) η).toSet,
      ∃ p ∈ (sys.inputSolutionZonoFloat Δt η V).toSet, y t = Φ *ᵥ y 0 + p) ∧
    ((0 : Vec ℝ n) ∈ V.toSet → ∀ X₀ : Zonotope (Vec 𝕋 n), y 0 ∈ X₀.toSet →
      y t ∈ (sys.timeIntervalZonoFloat Δt η X₀ ⊞ sys.inputSolutionZonoFloat Δt η V).toSet)
    := by -- --- PROOF ---
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hη.1
  set r := toReal Δt with hr
  have hden : (0:ℝ) < ((m + 2 : ℕ) : ℝ) + 2 := by positivity
  obtain ⟨B, hAB, hB⟩ := aux_box sys.A hΔt
  -- the longest member of the box, below the boxes the float bounds are taken at
  obtain ⟨M, hM, hMn⟩ := Real.Interval.exists_norm_eq_absMax (hAB _ (hÂZ 0))
  obtain ⟨hMA, hMW⟩ := hB M hM
  have htB : ‖(Real.Interval.smul t B).absMax‖ = t * ‖M‖ := by
    rw [Real.Interval.absMax_smul _ ht0, norm_smul, Real.norm_of_nonneg ht0, hMn]
  have hle₁ : ‖(Real.Interval.smul t B).absMax‖
      ≤ ‖(Real.Interval.smul t sys.A.matInterval.nominal).absMax‖ := by
    rw [htB, Real.Interval.absMax_smul _ ht0, norm_smul, Real.norm_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left (Real.Interval.norm_le_absMax hMA) ht0
  have hle₂ : ‖(Real.Interval.smul t B).absMax‖
      ≤ ‖(Zonotope.matSmul Δt Δt sys.A).matInterval.nominal.absMax‖ := by
    refine le_trans ?_ (Real.Interval.norm_le_absMax hMW)
    rw [htB, norm_smul, Real.norm_of_nonneg hΔt.le]
    exact mul_le_mul_of_nonneg_right htr (norm_nonneg _)
  -- the order is admissible at each of them
  have hε₁ : ‖(Real.Interval.smul t sys.A.matInterval.nominal).absMax‖
      / (((m + 2 : ℕ) : ℝ) + 2) < 1 := by
    obtain ⟨L, hL, hLn⟩ := Real.Interval.exists_norm_eq_absMax hMA
    refine lt_of_le_of_lt (le_trans (div_le_div_of_nonneg_right ?_ hden.le) hη.2) (by norm_num)
    refine le_trans ?_ (MatExp.norm_smul_le_normUpperBound sys.A.matInterval Δt hL)
    rw [Real.Interval.absMax_smul _ ht0, norm_smul, norm_smul, Real.norm_of_nonneg ht0,
      Real.norm_of_nonneg hΔt.le, hLn]
    exact mul_le_mul_of_nonneg_right htr (norm_nonneg _)
  have hε₂ : ‖(Zonotope.matSmul Δt Δt sys.A).matInterval.nominal.absMax‖
      / (((m + 2 : ℕ) : ℝ) + 2) < 1 :=
    lt_of_le_of_lt (le_trans (div_le_div_of_nonneg_right
      (MatExp.norm_absMax_le_normUpperBound _) hden.le) hε) (by norm_num)
  -- a longest input bounds every input
  have hcpt : IsCompact V.toSet := Zonotope.isCompact_toSet V
  obtain ⟨v₀, hv₀, hmax⟩ := hcpt.exists_isMaxOn ⟨u 0, huV 0 ⟨le_rfl, ht0⟩⟩
    continuous_norm.continuousOn
  obtain ⟨ρh, ρu, hρh, hρu, heq⟩ := Real.MatExp.exists_peanoBaker_expansion hÂ
    (fun s => hAB _ (hÂZ s)) hu ht0 hyc hy (ν := ‖v₀‖) (fun s hs => hmax (huV s hs)) (m + 2)
    (lt_of_le_of_lt (div_le_div_of_nonneg_right hle₁ hden.le) hε₁)
  have hρh₁ := hρh.trans (mul_le_mul_of_nonneg_left
    (Real.MatExp.expRemainderBound_mono _ hle₁ hε₁) (norm_nonneg _))
  have hρh₂ := hρh.trans (mul_le_mul_of_nonneg_left
    (Real.MatExp.expRemainderBound_mono _ hle₂ hε₂) (norm_nonneg _))
  have hρu₁ := hρu.trans (mul_le_mul_of_nonneg_left
    (Real.MatExp.expRemainderBound_mono _ hle₁ hε₁) (mul_nonneg ht0 (norm_nonneg _)))
  -- the state's half and the input's half
  have hhom := MatExp.exists_mem_expMatZonoEnclosure_of_remainder sys.A hÂ hÂZ hΔt hε hη.2
    (y 0) ρh
  have hinp := fun h0 => sys.peanoBakerInput_mem_inputSolutionZonoFloat hÂ hÂZ hu hΔt hη ht0 htr
    huV h0 hv₀ hρu₁
  refine ⟨fun h => ?_, fun h0 X₀ hX₀ => ?_⟩
  · obtain ⟨Φ, hΦ, hΦy⟩ := hhom.2 hρh₂
    refine ⟨Φ, hΦ, _, hinp (Or.inl h), ?_⟩
    rw [heq, ← hΦy, h]
  · obtain ⟨Φ, hΦ, F, hF, hΦy⟩ := hhom.1 t ht0 htr hρh₁
    rw [heq, hΦy]
    refine Plus.plus_outer (sys.timeIntervalZonoFloat Δt (m + 2) X₀) _
      (Set.add_mem_add ?_ (hinp (Or.inr h0)))
    refine Plus.plus_outer _ _ (Set.add_mem_add (LinComb.linComb_outer _ _ ?_) ?_)
    · refine ⟨y 0, hX₀, Φ *ᵥ y 0, ?_, 1 - t / r, ⟨?_, ?_⟩, by rw [sub_sub_cancel]⟩
      · exact Mtimes.mtimes_outer (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) _ X₀
          (Set.mem_biUnion hΦ (Set.mem_image_of_mem _ hX₀))
      · linarith [div_le_one_of_le₀ htr hΔt.le]
      · linarith [div_nonneg ht0 hΔt.le]
    · exact Mtimes.mtimes_outer (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) _ X₀
        (Set.mem_biUnion hF (Set.mem_image_of_mem _ hX₀))

/-- The integral equation from the time `a` on. -/
private theorem aux_shift {Â : ℝ → Mat ℝ n n} {u x : ℝ → Vec ℝ n} {H : ℝ}
    (hÂ : ∀ i j a b, IntervalIntegrable (fun s => Â s i j) volume a b)
    (hu : ∀ a b, IntervalIntegrable u volume a b) (hxc : ContinuousOn x (Set.Icc 0 H))
    (hx : ∀ s ∈ Set.Icc 0 H, x s = x 0 + ∫ σ in (0:ℝ)..s, (Â σ *ᵥ x σ + u σ)) {a : ℝ}
    (ha : 0 ≤ a) : -- --- CONCL ---
    ∀ s, 0 ≤ s → a + s ≤ H →
      x (a + s) = x a + ∫ σ in (0:ℝ)..s, (Â (a + σ) *ᵥ x (a + σ) + u (a + σ))
    := by -- --- PROOF ---
  intro s hs hsH
  have hint : ∀ b, 0 ≤ b → b ≤ H →
      IntervalIntegrable (fun σ => Â σ *ᵥ x σ + u σ) volume 0 b := fun b hb hbH =>
    (Real.MatExp.intervalIntegrable_mulVec hÂ (by
      rw [Set.uIcc_of_le hb]; exact hxc.mono (Set.Icc_subset_Icc_right hbH))).add (hu 0 b)
  have h₁ := hint a ha (by linarith)
  have h₂ := hint (a + s) (by linarith) hsH
  rw [intervalIntegral.integral_comp_add_left (fun σ => Â σ *ᵥ x σ + u σ) a, add_zero,
    hx a ⟨ha, by linarith⟩, hx (a + s) ⟨by linarith, hsH⟩,
    ← intervalIntegral.integral_add_adjacent_intervals h₁ (h₁.symm.trans h₂), add_assoc]


-- =======================================  MAIN THEOREM  ======================================= --

/-- The sets `reachZonoVaryingFloat` returns hold every run whose parameters vary in the matrix
zonotopes, `Rtp` at the end of the step and `Rti` at every time of it. -/
theorem LinParamSys.reachZonoVaryingFloat_outer [ToRat 𝕋] (sys : LinParamSys 𝕄𝒵[𝕋] n)
    {c : Vec 𝕋 n} (hc : Scalar.toRealVec c = sys.c)
    {params : Reach.InputParams (Zonotope (Vec 𝕋 n)) (Zonotope (Vec 𝕋 sys.m)) ℚ}
    {options : LinearSys.ReachFloatOptions 𝕋} : -- --- CONCL ---
    ∀ Rs ∈ sys.reachZonoVaryingFloat c params options,
      ∃ N : ℕ, (N : ℝ) * toReal options.Δt = (params.tFinal : ℝ) - params.tStart ∧
        Rs.length = N ∧ ∀ {A : ℝ → Mat ℝ n n} {B : ℝ → Mat ℝ n sys.m} {x : ℝ → Vec ℝ n}
          {u : ℝ → Vec ℝ sys.m},
          sys.IsTrajectory (S := 𝒵[𝕋]) (Set.Icc 0 ((params.tFinal : ℝ) - params.tStart))
            params.X₀ params.U x u A B →
          ∀ (k : ℕ) (hk : k < Rs.length), x (((k : ℝ) + 1) * toReal options.Δt) ∈ Rs[k].Rtp.toSet ∧
            ∀ t ∈ Set.Icc ((k : ℝ) * toReal options.Δt) (((k : ℝ) + 1) * toReal options.Δt),
              x t ∈ Rs[k].Rti.toSet := by -- --- PROOF ---
  intro Rs (h : sys.reachZonoVaryingFloat c params options = some Rs)
  obtain ⟨X₀, U, tStart, tFinal⟩ := params
  obtain ⟨⟨Δt, η₀⟩, ρ⟩ := options
  dsimp only at h ⊢
  simp only [LinParamSys.reachZonoVaryingFloat, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨N, hN, η, hη, rfl⟩ := h
  obtain ⟨hΔt, hNΔt⟩ := Reach.steps_spec_toReal _ hN
  obtain ⟨hε, hadm⟩ := sys.reachZonoOrderFloat_spec η hη
  set H := (tFinal : ℝ) - tStart
  have hH0 : 0 ≤ H := by rw [← hNΔt]; positivity
  refine ⟨N, hNΔt, LinParamSys.length_zonoStepsFloat _ _ _ _ _ _,
    fun {A B x uIn} trajB => ?_⟩
  -- the input set of the state space holds the run's combined input
  set V : Zonotope (Vec 𝕋 n) := Mtimes.mtimes (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) sys.B U
    ⊞ Zonotope.point c with hV
  obtain ⟨u, traj⟩ : ∃ u : ℝ → Vec ℝ n, sys.IsCanonicalTrajectory (S := 𝒵[𝕋])
      (Set.Icc 0 H) X₀ V x u A := by
    refine ⟨_, trajB.canonical fun s hs => ?_⟩
    have hBu : B s *ᵥ uIn s ∈ (B s *ᵥ ·) '' toSet U := ⟨uIn s, trajB.input s hs, rfl⟩
    exact Plus.plus_outer _ _ (Set.add_mem_add
      (Mtimes.mtimes_outer (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) sys.B U
        (Set.mem_iUnion₂.mpr ⟨B s, trajB.paramB s hs, hBu⟩))
      (show sys.c ∈ (Zonotope.point c).toSet by
        rw [Zonotope.toSet_point, Set.mem_singleton_iff]; exact hc.symm))
  -- the integral equation at an integrable parameter, the input cut off outside the horizon
  obtain ⟨Â, hÂ, hÂZ, hx⟩ := traj.exists_integral_eq_of_measurable
    (Zonotope.isCompact_toSet_mat sys.A) hH0 le_rfl
  have hV0 : u 0 ∈ V.toSet := traj.input 0 ⟨le_rfl, hH0⟩
  classical
  set ũ : ℝ → Vec ℝ n := (Set.Icc 0 H).piecewise u fun _ => u 0 with hũ
  have hũr : ∀ s ∈ Set.Icc 0 H, ũ s = u s := fun s hs =>
    Set.piecewise_eq_of_mem _ _ _ hs
  have hũV : ∀ s, ũ s ∈ V.toSet := fun s => by
    by_cases hs : s ∈ Set.Icc 0 H
    · rw [hũr s hs]; exact traj.input s hs
    · rw [hũ, Set.piecewise_eq_of_notMem _ _ _ hs]; exact hV0
  -- it is integrable, and the equation is the same
  have hũi : ∀ a b, IntervalIntegrable ũ volume a b := fun a b => by
    obtain ⟨C, hC⟩ := (Zonotope.isCompact_toSet V).isBounded.exists_norm_le
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne ?_
      (Filter.Eventually.of_forall fun s => hC _ (hũV s))
    exact AEStronglyMeasurable.piecewise measurableSet_Icc traj.meas aestronglyMeasurable_const
  have hxũ : ∀ s ∈ Set.Icc 0 H, x s = x 0 + ∫ σ in (0:ℝ)..s, (Â σ *ᵥ x σ + ũ σ) := by
    intro s hs
    refine (hx s hs).trans (congrArg (x 0 + ·) (intervalIntegral.integral_congr fun σ hσ => ?_))
    rw [Set.uIcc_of_le hs.1] at hσ
    have h := hũr σ ⟨hσ.1, hσ.2.trans hs.2⟩
    show Â σ *ᵥ x σ + u σ = Â σ *ᵥ x σ + ũ σ
    rw [h]
  -- the steps
  refine LinParamSys.zonoStepsFloat_outer (H := H) hΔt.le hNΔt.le (fun t ht htH => ?_) traj.init
    (fun t ht htH => ?_)
  · -- the equation from `t - Δt` on, over a whole step
    set a := t - toReal Δt with ha
    have hshift := aux_shift hÂ hũi traj.cont hxũ (a := a) (by linarith)
    have hÂa : ∀ i j b d, IntervalIntegrable (fun s => Â (a + s) i j) volume b d :=
        fun i j b d => by
      simpa using (hÂ i j (a + b) (a + d)).comp_add_left a
    have hũa : ∀ b d, IntervalIntegrable (fun s => ũ (a + s)) volume b d := fun b d => by
      simpa using (hũi (a + b) (a + d)).comp_add_left a
    have hstep := (aux_step sys (y := fun s => x (a + s)) hÂa (fun s => hÂZ _) hũa hΔt hε hadm
      (V := V) hΔt.le le_rfl (fun s _ => hũV _)
      (traj.cont.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (fun s hs => by simpa using hshift s hs.1 (by linarith [hs.2]))).1 rfl
    obtain ⟨Φ, hΦ, p, hp, hxt⟩ := hstep
    refine ⟨Φ, by rwa [Zonotope.materialiseMat_eq], p,
      Reduce.reduce_outer (sys.inputSolutionZonoFloat Δt η V) ρ hp, ?_⟩
    simpa [ha] using hxt
  · -- the first window, with the origin among the inputs
    have hV₀ : ∀ v ∈ V.toSet, ∀ μ ∈ Set.Icc (0:ℝ) 1, (1 - μ) • v ∈
        (LinComb.linComb (Zonotope.point fun _ => (zero : 𝕋)) V : Zonotope (Vec 𝕋 n)).toSet :=
      fun v hv μ hμ => LinComb.linComb_outer (Zonotope.point fun _ => (zero : 𝕋)) V
        ⟨0, by
          rw [show toSet (Zonotope.point fun _ => (zero : 𝕋) : Zonotope (Vec 𝕋 n)) = _ from
            Zonotope.toSet_point _, Set.mem_singleton_iff]
          funext i; exact toReal_zero.symm, v, hv, μ, hμ, by simp⟩
    refine Reduce.reduce_outer (sys.timeIntervalZonoFloat Δt η X₀ ⊞ sys.inputSolutionZonoFloat Δt η
      (LinComb.linComb (Zonotope.point fun _ => zero) V)) ρ
      ((aux_step sys hÂ hÂZ hũi hΔt hε hadm ht.1 ht.2
      (fun s _ => ?_) (traj.cont.mono (Set.Icc_subset_Icc_right htH))
      (fun s hs => hxũ s ⟨hs.1, hs.2.trans htH⟩)).2 ?_ X₀ traj.init)
    · simpa using hV₀ _ (hũV s) 0 ⟨le_rfl, zero_le_one⟩
    · simpa using hV₀ _ hV0 1 ⟨zero_le_one, le_rfl⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
