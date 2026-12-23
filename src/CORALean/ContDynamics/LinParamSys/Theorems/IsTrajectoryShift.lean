module

public import CORALean.ContDynamics.LinParamSys.LinParamSys
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# A run of a varying parametric system from a later time on

The rest of a run is a run of the same system from the state it has reached. The integral splits at
`a`, as the integrand is measurable and, with compact sets of matrices and inputs, bounded.

## Inputs
* `sys` – linear parametric system
* `X₀` – initial set of the run
* `Y` – initial set of the rest
* `U` – input set
* `H` – horizon of the run
* `x` – states
* `u` – inputs
* `A` – matrices
* `B` – input matrices
* `a` – start of the rest
* `t` – horizon of the rest

## Hypotheses
* `hA` – the matrices are in a compact set
* `hB` – the input matrices are in a compact set
* `hU` – the inputs are in a compact set
* `traj` – run on `[0, H]`
* `ha` – the start is not negative
* `haH` – the horizon of the rest is within the run
* `hY` – the state at the start of the rest is in the new initial set

## Conclusion
* the shifted functions are a run
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix ContSetLike MeasureTheory

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ} {𝕄 : ℕ → ℕ → Type} [∀ m n, ContSetLike (𝕄 m n) (Mat ℝ m n)] {S : ℕ → Type}
  [∀ n, ContSetLike (S n) (Vec ℝ n)]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A bounded measurable matrix times a bounded measurable vector is integrable. -/
private theorem aux_integrable {m : ℕ} {T : Set ℝ} (hT : volume T ≠ ⊤) (hTm : MeasurableSet T)
    {M : ℝ → Mat ℝ n m} {v : ℝ → Vec ℝ m} (hM : AEStronglyMeasurable M (volume.restrict T))
    (hv : AEStronglyMeasurable v (volume.restrict T)) {CM Cv : ℝ} (hCM : ∀ s ∈ T, ‖M s‖ ≤ CM)
    (hCv : ∀ s ∈ T, ‖v s‖ ≤ Cv) : -- --- CONCL ---
    IntegrableOn (fun s => M s *ᵥ v s) T := by -- --- PROOF ---
  haveI : IsFiniteMeasure (volume.restrict T) := ⟨by simpa using hT.lt_top⟩
  refine Integrable.of_bound ?_ (CM * Cv) ?_
  · exact (Continuous.matrix_mulVec continuous_fst continuous_snd).comp_aestronglyMeasurable
      (hM.prodMk hv)
  · refine (ae_restrict_iff' hTm).mpr (.of_forall fun s hs => ?_)
    exact (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul (hCM s hs) (hCv s hs)
      (norm_nonneg _) ((norm_nonneg _).trans (hCM s hs)))


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.IsTrajectory.shift {sys : LinParamSys 𝕄 n} (hA : IsCompact (toSet sys.A))
    (hB : IsCompact (toSet sys.B)) {X₀ Y : S n} {U : S sys.m} (hU : IsCompact (toSet U)) {H : ℝ}
    {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ sys.m} {A : ℝ → Mat ℝ n n} {B : ℝ → Mat ℝ n sys.m}
    (traj : sys.IsTrajectory (Set.Icc 0 H) X₀ U x u A B) {a t : ℝ} (ha : 0 ≤ a)
    (haH : a + t ≤ H) (hY : x a ∈ toSet Y) : -- --- CONCL ---
    sys.IsTrajectory (Set.Icc 0 t) Y U (fun s => x (a + s)) (fun s => u (a + s))
      (fun s => A (a + s)) (fun s => B (a + s)) := by -- --- PROOF ---
  have hmem : ∀ s ∈ Set.Icc 0 t, a + s ∈ Set.Icc 0 H := fun s hs =>
    ⟨add_nonneg ha hs.1, (add_le_add_right hs.2 a).trans haH⟩
  -- a shift keeps the measure
  have hqmp : Measure.QuasiMeasurePreserving (fun s : ℝ => a + s)
      (volume.restrict (Set.Icc 0 t)) (volume.restrict (Set.Icc 0 H)) := by
    have h := (measurePreserving_add_left volume a).restrict_preimage
      (measurableSet_Icc (a := 0) (b := H))
    exact h.quasiMeasurePreserving.mono_left
      (Measure.restrict_mono hmem le_rfl).absolutelyContinuous
  refine ⟨by simpa using hY, fun s hs => traj.input _ (hmem s hs),
    fun s hs => traj.param _ (hmem s hs), fun s hs => traj.paramB _ (hmem s hs),
    traj.meas.comp_quasiMeasurePreserving hqmp,
    traj.measParam.comp_quasiMeasurePreserving hqmp,
    traj.measParamB.comp_quasiMeasurePreserving hqmp,
    traj.cont.comp (by fun_prop) hmem, fun s hs => ?_⟩
  -- the derivative is integrable on the horizon
  obtain ⟨CA, hCA⟩ := hA.isBounded.exists_norm_le
  obtain ⟨CB, hCB⟩ := hB.isBounded.exists_norm_le
  obtain ⟨CU, hCU⟩ := hU.isBounded.exists_norm_le
  obtain ⟨Cx, hCx⟩ := (isCompact_Icc.image_of_continuousOn traj.cont).isBounded.exists_norm_le
  have hvol : volume (Set.Icc 0 H) ≠ ⊤ := measure_Icc_lt_top.ne
  have hint : IntegrableOn (fun s => A s *ᵥ x s + B s *ᵥ u s + sys.c) (Set.Icc 0 H) :=
    ((aux_integrable hvol measurableSet_Icc traj.measParam
      (traj.cont.aestronglyMeasurable measurableSet_Icc) (fun s hs => hCA _ (traj.param s hs))
      fun s hs => hCx _ ⟨s, hs, rfl⟩).add (aux_integrable hvol measurableSet_Icc traj.measParamB
      traj.meas (fun s hs => hCB _ (traj.paramB s hs)) fun s hs => hCU _ (traj.input s hs))).add
      (integrableOn_const hvol)
  have hsub : ∀ {b d : ℝ}, b ∈ Set.Icc 0 H → d ∈ Set.Icc 0 H → IntervalIntegrable
      (fun s => A s *ᵥ x s + B s *ᵥ u s + sys.c) volume b d := fun hb hd =>
    (hint.mono_set (Set.uIcc_subset_Icc hb hd)).intervalIntegrable
  -- the integral splits at `a`
  have h0 : (0:ℝ) ∈ Set.Icc 0 H := ⟨le_rfl, (hmem s hs).1.trans (hmem s hs).2⟩
  have haI : a ∈ Set.Icc 0 H := ⟨ha, by linarith [(hmem s hs).2, hs.1]⟩
  have h1 := traj.flow _ (hmem s hs)
  have h2 := traj.flow a haI
  rw [← intervalIntegral.integral_add_adjacent_intervals (hsub h0 haI) (hsub haI (hmem s hs)),
    ← add_assoc, ← h2] at h1
  have h3 := intervalIntegral.integral_comp_add_left (a := 0) (b := s)
    (fun σ => A σ *ᵥ x σ + B σ *ᵥ u σ + sys.c) a
  rw [add_zero] at h3
  show x (a + s) = x (a + 0) + _
  rw [h1, h3, add_zero]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
