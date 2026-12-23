module

public import CORALean.ContDynamics.LinParamSys.Operations.ReachZonoStateFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.ExpIntegralMemConstInputSolutionFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.InputReachSubsetInputSolutionZonoFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.IsConstTrajectoryToLinearSys
public import CORALean.ContDynamics.LinParamSys.Theorems.LengthZonoStepsFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.ReachZonoOrderFloatSpec
public import CORALean.ContDynamics.LinParamSys.Theorems.TimeIntervalOneParamFloatOuter
public import CORALean.ContDynamics.LinParamSys.Theorems.ZonoStepsFloatOuter
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpmOneParamFloatOuter
public import CORALean.ContDynamics.LinearSys.Theorems.AestronglyMeasurableInput
public import CORALean.ContDynamics.LinearSys.Theorems.ExpIntegralConstInput
public import CORALean.ContDynamics.LinearSys.Theorems.InputReachMono
public import CORALean.ContDynamics.LinearSys.Theorems.IntervalIntegrableExpSubMulVec
public import CORALean.ContDynamics.LinearSys.Theorems.VariationOfConstants

@[expose] public section

/-!
# `LinParamSys.reachZonoStateFloat` holds every run with a constant parameter

A run at `A` is a run of the point system of `A` under `V`. On the first window
`x(t) = e^{At} x(0) + ∫₀ᵗ e^{Aσ}dσ ũ` plus what the centered input adds by `t`, which it can also
add by `Δt` as `0 ∈ Ũ`. On a later one, with `e^{AΔt}` in the set of [1, Thm. 1],
`x(t) = e^{AΔt} x(t - Δt)` plus the input's part of the step `[t - Δt, t]`, and `x(t - Δt)` is in
the window before; the windows follow, and so do the sets at the step times from `x(0) ∈ X₀`
(`LinParamSys.zonoStepsFloat_outer`).

## Inputs
* `Z` – matrix zonotope of the system
* `X₀` – initial set
* `V` – input set in the state space
* `Δt` – step size
* `η₀` – Taylor order
* `ρ` – zonotope order
* `N` – number of steps
* `H` – time horizon of the runs

## Hypotheses
* `hΔt` – step positive
* `hH` – the steps end by the horizon

## Conclusion
* the returned sets hold every run of every member, at each step's end and at every time of it

## References

* [1] [M. Althoff and J. M. Dolan. "Reachability Computation of Low-Order Models for the Safety
      Verification of High-Order Road Vehicle Models". 2012 American Control Conference (ACC),
      2012.](../../../../../references/2012/althoff-acc-low-order-models.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float
open Matrix ContSet ContSetLike NormedSpace MeasureTheory FloatOps SoundFloatArithmetic Pointwise

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- One step of a run: the state a step before, moved by `e^{AΔ}`, plus what the input adds. -/
private theorem LinParamSys.aux_step_mem {A : Mat ℝ n n} {T : Set ℝ}
    {X₀ V : Zonotope (Vec 𝕋 n)} {x u : ℝ → Vec ℝ n}
    (lin : (LinearSys.canonical A : LinearSys ℝ n).IsCanonicalTrajectory (S := 𝒵[𝕋]) T X₀ V x u)
    {Δ t : ℝ} (hΔ : 0 ≤ Δ) (ht : Δ ≤ t) (hT : Set.Icc 0 t ⊆ T) : -- --- CONCL ---
    ∃ y ∈ (LinearSys.canonical A : LinearSys ℝ n).inputReach (S := 𝒵[𝕋]) V Δ,
      x t = exp (Δ • A) *ᵥ x (t - Δ) + y := by -- --- PROOF ---
  have ha : 0 ≤ t - Δ := by linarith
  have hsub : Set.Icc (t - Δ) t ⊆ T := (Set.Icc_subset_Icc_left ha).trans hT
  have hvoc := lin.variation_of_constants hT ha (by linarith) (CompactSet.isBounded_toSet V)
  refine ⟨_, ⟨fun s => u (t - Δ + s), fun s hs => lin.input _ (hsub ⟨by linarith [hs.1],
    by linarith [hs.2]⟩), ?_, rfl⟩, ?_⟩
  · -- the shifted input is measurable
    have hpre : (fun σ : ℝ => t - Δ + σ) ⁻¹' Set.Icc (t - Δ) t = Set.Icc 0 Δ := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_Icc]
      constructor <;> exact fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
    have hmp : MeasurePreserving (fun σ : ℝ => t - Δ + σ) (volume.restrict (Set.Icc 0 Δ))
        (volume.restrict (Set.Icc (t - Δ) t)) := by
      rw [← hpre]
      exact (measurePreserving_add_left volume (t - Δ)).restrict_preimage measurableSet_Icc
    exact (lin.aestronglyMeasurable_input hsub).comp_measurePreserving hmp
  · -- the integral over the step, shifted to start at zero
    have hcomp := intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := Δ)
      (fun σ : ℝ => exp ((t - σ) • A) *ᵥ u σ) (t - Δ)
    rw [add_zero, sub_add_cancel] at hcomp
    have hA : Scalar.toRealMat (LinearSys.canonical A : LinearSys ℝ n).A = A :=
      Scalar.toRealMat_real A
    rw [hA] at hvoc ⊢
    rw [hvoc, sub_sub_cancel, ← hcomp]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    show exp ((t - (t - Δ + s)) • A) *ᵥ u (t - Δ + s) = _
    rw [show t - (t - Δ + s) = Δ - s from by ring]

/-- The run on the first window. -/
private theorem LinParamSys.aux_first_mem {Z E : Zonotope (Mat 𝕋 n n)} {A : Mat ℝ n n}
    {T : Set ℝ} {X₀ V : Zonotope (Vec 𝕋 n)} {x u : ℝ → Vec ℝ n}
    (lin : (LinearSys.canonical A : LinearSys ℝ n).IsCanonicalTrajectory (S := 𝒵[𝕋]) T X₀ V x u)
    (h1 : Z.h = 1) (hA : A ∈ Z.toSet) {Δt : 𝕋} {η : ℕ} (hΔt : 0 < toReal Δt)
    (hE : exp (toReal Δt • A) ∈ E.toSet)
    (hadm : (LinParamSys.canonical (𝕄 := ℐ[𝕋]) Z.matInterval).IsOrderAdmissibleFloat Δt Δt η)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ toReal Δt)
    (hT : Set.Icc 0 t ⊆ T) : -- --- CONCL ---
    x t ∈ (LinParamSys.step_reachZonoFirst Z E Δt η X₀ V).toSet := by -- --- PROOF ---
  have h2 : 2 ≤ η := hadm.1
  set uc : Vec 𝕋 n := ScalarCenter.centerVec (S := 𝒵[𝕋]) V with huc
  set ũ : Vec ℝ n := Scalar.toRealVec uc with hũ
  have hvoc := lin.variation_of_constants hT le_rfl ht0 (CompactSet.isBounded_toSet V)
  have hAA : Scalar.toRealMat (LinearSys.canonical A : LinearSys ℝ n).A = A :=
    Scalar.toRealMat_real A
  rw [hAA, sub_zero] at hvoc
  -- the input, split along `V ⊆ {ũ} ⊞ Ũ`
  have hmem₀ : ∀ s ∈ Set.Icc (0:ℝ) t, u s - ũ ∈ toSet (Recenter.recenter V) :=
    fun s hs => Recenter.sub_center_mem_recenter (lin.input s (hT hs))
  have hmeas₀ : AEStronglyMeasurable (fun s => u s - ũ) (volume.restrict (Set.Icc 0 t)) :=
    (lin.aestronglyMeasurable_input hT).sub aestronglyMeasurable_const
  have hint₁ := intervalIntegrable_expSub_mulVec (S := 𝒵[𝕋]) (A := A) (c := t) ht0
    (CompactSet.isBounded_toSet (OfScalarPoint.ofVec (S := 𝒵[𝕋]) uc : Zonotope (Vec 𝕋 n)))
    (fun _ _ => OfScalarPoint.mem_ofVec (S := 𝒵[𝕋]) uc) aestronglyMeasurable_const
  have hint₀ := intervalIntegrable_expSub_mulVec (S := 𝒵[𝕋]) (A := A) (c := t) ht0
    (CompactSet.isBounded_toSet (Recenter.recenter V)) hmem₀ hmeas₀
  have hsum : (∫ s in (0:ℝ)..t, exp ((t - s) • A) *ᵥ u s)
      = Real.MatExp.expIntegral A t *ᵥ ũ + ∫ s in (0:ℝ)..t, exp ((t - s) • A) *ᵥ (u s - ũ) := by
    rw [← Real.MatExp.expIntegral_constInput A ũ ht0, ← intervalIntegral.integral_add hint₁ hint₀]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← Matrix.mulVec_add, add_sub_cancel]
  -- the three parts of the first window
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h2
  have h₁ := LinParamSys.timeIntervalOneParamFloat_outer Z h1 hΔt hadm.2 X₀ hA hE lin.init ht0 ht
  have hAI := Zonotope.matInterval_contains Z hA
  have h₂ := LinParamSys.expIntegral_mem_constInputSolutionFloat _ hΔt hadm (A := A) hAI uc ht0 ht
  have h₃ := (LinParamSys.canonical (𝕄 := 𝕄𝒵[𝕋]) Z).inputReach_subset_inputSolutionZonoFloat
    hΔt hadm hA (Recenter.recenter V)
    ((LinearSys.canonical A : LinearSys ℝ n).inputReach_mono (S := 𝒵[𝕋])
      (CompactSet.isBounded_toSet _) (Recenter.zero_mem_recenter V) ht0 ht
      ⟨fun s => u s - ũ, hmem₀, hmeas₀, by rw [hAA]⟩)
  -- added up
  rw [hvoc, hsum, ← add_assoc]
  exact Plus.plus_outer _ ((LinParamSys.canonical (𝕄 := 𝕄𝒵[𝕋]) Z).inputSolutionZonoFloat Δt
    (m + 2) (Recenter.recenter V))
    (Set.add_mem_add (Plus.plus_outer (LinParamSys.timeIntervalOneParamFloat Z E Δt (m + 2) X₀)
      ((LinParamSys.canonical (𝕄 := ℐ[𝕋]) Z.matInterval).constInputSolutionFloat Δt (m + 2) uc)
      (Set.add_mem_add h₁ h₂)) h₃)


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.reachZonoStateFloat_outer [ToRat 𝕋] {Z : Zonotope (Mat 𝕋 n n)}
    {X₀ V : Zonotope (Vec 𝕋 n)} {Δt : 𝕋} {η₀ ρ N : ℕ} {H : ℝ} (hΔt : 0 < toReal Δt)
    (hH : (N : ℝ) * toReal Δt ≤ H) : -- --- CONCL ---
    ∀ Rs ∈ LinParamSys.reachZonoStateFloat Z X₀ V Δt η₀ ρ N, Rs.length = N ∧
      ∀ {A : Mat ℝ n n} {x u : ℝ → Vec ℝ n},
        (LinParamSys.canonical (𝕄 := 𝕄𝒵[𝕋]) Z).IsCanonicalConstTrajectory (S := 𝒵[𝕋])
          (Set.Icc 0 H) X₀ V x u A →
        ∀ (k : ℕ) (hk : k < Rs.length), x (((k : ℝ) + 1) * toReal Δt) ∈ Rs[k].Rtp.toSet ∧
          ∀ t ∈ Set.Icc ((k : ℝ) * toReal Δt) (((k : ℝ) + 1) * toReal Δt),
            x t ∈ Rs[k].Rti.toSet := by -- --- PROOF ---
  intro Rs (h : LinParamSys.reachZonoStateFloat Z X₀ V Δt η₀ ρ N = some Rs)
  simp only [LinParamSys.reachZonoStateFloat, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨η, hη, E, hE, rfl⟩ := h
  refine ⟨LinParamSys.length_zonoStepsFloat _ _ _ _ _ _, fun {A x u} traj => ?_⟩
  -- one generator, as the exponential was found
  have h1 : Z.h = 1 := by
    by_contra h0
    simp [MatExp.expmOneParam, h0] at hE
  -- the point system of `A`, at an admissible order
  have lin := traj.toLinearSys
  obtain ⟨-, hadm⟩ := (LinParamSys.canonical (𝕄 := 𝕄𝒵[𝕋]) Z).reachZonoOrderFloat_spec η hη
  have hEA := MatExp.exp_mem_expmOneParam Z hΔt.le η traj.param E hE
  refine LinParamSys.zonoStepsFloat_outer (H := H) hΔt.le hH
    (fun s hs hsH => ?_) lin.init (fun s hs hsH => ?_)
  · -- a step
    obtain ⟨y, hy, hxs⟩ := LinParamSys.aux_step_mem lin hΔt.le hs (Set.Icc_subset_Icc_right hsH)
    exact ⟨_, hEA, y, Reduce.reduce_outer
      ((LinParamSys.canonical (𝕄 := 𝕄𝒵[𝕋]) Z).inputSolutionZonoFloat Δt η V) ρ
      ((LinParamSys.canonical (𝕄 := 𝕄𝒵[𝕋]) Z).inputReach_subset_inputSolutionZonoFloat hΔt hadm
        traj.param V hy), hxs⟩
  · -- the first window
    exact Reduce.reduce_outer (LinParamSys.step_reachZonoFirst Z E Δt η X₀ V) ρ
      (LinParamSys.aux_first_mem lin h1 traj.param hΔt hEA hadm hs.1 hs.2
        (Set.Icc_subset_Icc_right hsH))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
