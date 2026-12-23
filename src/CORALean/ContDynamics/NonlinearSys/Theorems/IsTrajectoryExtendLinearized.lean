module

public import CORALean.ContDynamics.LinearSys.Theorems.CanonicalFloatInput
public import CORALean.ContDynamics.LinearSys.Theorems.IsFlowExtend
public import CORALean.ContDynamics.NonlinearSys.Theorems.OneStepFloatOuter

@[expose] public section

/-!
# A run whose field stays in an input set goes on for the linearized system

A run on `[0, T]` of a nonlinear system need not go on, but in `x - x✱` it is a flow of
`δ̇ = A δ + ũ`, `ũ ∈ V`, which does (`LinearSys.IsFlow.extend`). The longer flow is a run of the
system `f(z, w) = A(z - x✱) + w`, and it is `x` on `[0, T]`. So whatever holds the runs over a whole
step whose field stays in `V` holds the shorter ones.

## Inputs
* `sys` – system
* `A` – state matrix
* `xs` – expansion point
* `V` – input set
* `R` – start set
* `U` – input set of the run
* `T` – length of the run
* `T'` – length to go on to
* `x` – states of the run
* `u` – inputs of the run
* `y` – outputs of the run

## Hypotheses
* `hVb` – the input set is bounded
* `hT` – the run has a nonnegative length
* `hTT` – the length to go on to is not smaller
* `traj` – it is a run
* `hV` – its field less the linear part stays in the input set

## Conclusion
* a run over the longer time whose field stays in the input set, equal to the given one on `[0, T]`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic ContSet ContSetLike Matrix MeasureTheory

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.IsTrajectory.extend_linearized {sys : NonlinearSys n m} (A : Mat 𝕋 n n)
    (xs : Vec 𝕋 n) {V : Set (Vec ℝ n)} {R : Set (Vec ℝ n)} {U : Set (Vec ℝ m)} {T T' : ℝ}
    {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q} (hVb : Bornology.IsBounded V)
    (hT : 0 ≤ T) (hTT : T ≤ T') (traj : sys.IsTrajectory (S := ExactSet) (Set.Icc 0 T) R U x u y)
    (hV : ∀ t ∈ Set.Icc 0 T,
      sys.f (x t) (u t) - Scalar.toRealMat A *ᵥ (x t - toRealVec xs) ∈ V) : -- --- CONCL ---
    ∃ (sys' : NonlinearSys n n) (x' w : ℝ → Vec ℝ n) (y' : ℝ → Vec ℝ sys'.q),
      sys'.IsTrajectory (S := ExactSet) (Set.Icc 0 T') R V x' w y' ∧
      (∀ t ∈ Set.Icc 0 T',
        sys'.f (x' t) (w t) - Scalar.toRealMat A *ᵥ (x' t - toRealVec xs) ∈ V) ∧
      ∀ t ∈ Set.Icc 0 T, x' t = x t := by -- --- PROOF ---
  -- `δ = x - x✱` is a flow of the linearized system, and goes on up to `T'`
  have hflow : (LinearSys.canonicalFloat A : LinearSys 𝕋 n).IsFlow V T
      (fun t => x t - toRealVec xs) :=
    ⟨_, traj.linearize_sub (lsys := LinearSys.canonicalFloat A) measurableSet_Icc
      (Set.mem_singleton _) hV⟩
  obtain ⟨z, ⟨w, ztraj⟩, hz⟩ := hflow.extend hVb hT hTT
  -- `z + x✱` is a run of `f(z, w) = A(z - x✱) + w`
  let sys' : NonlinearSys n n :=
    ⟨fun p w => Scalar.toRealMat A *ᵥ (p - toRealVec xs) + w, 0, fun _ _ => 0⟩
  have hsub : ∀ s, z s + toRealVec xs - toRealVec xs = z s := fun s => add_sub_cancel_right _ _
  have hAc : ContinuousOn (fun s => Scalar.toRealMat A *ᵥ z s) (Set.Icc 0 (T')) :=
    (Matrix.mulVecLin (Scalar.toRealMat A)).continuous_of_finiteDimensional.comp_continuousOn
      ztraj.cont
  have hmeas : AEStronglyMeasurable (fun s => Scalar.toRealMat A *ᵥ z s + w s)
      (volume.restrict (Set.Icc 0 (T'))) :=
    (hAc.aestronglyMeasurable measurableSet_Icc).add ztraj.meas
  have hz0 : z 0 = x 0 - toRealVec xs := hz 0 ⟨le_rfl, hT⟩
  have traj' : sys'.IsTrajectory (S := ExactSet) (Set.Icc 0 (T')) R V
      (fun t => z t + toRealVec xs) w (fun _ => 0) := by
    refine ⟨?_, ztraj.input, ?_, fun t ht => ?_, ztraj.cont.add continuousOn_const,
      fun t ht => ?_, fun _ _ => rfl⟩
    · show z 0 + _ ∈ _
      rw [hz0, sub_add_cancel]; exact traj.init
    · simpa only [sys', hsub] using hmeas
    · -- a continuous part and a bounded measurable one
      simp only [sys', hsub]
      have hsubI : Set.Icc 0 t ⊆ Set.Icc 0 (T') := Set.Icc_subset_Icc_right ht.2
      refine IntervalIntegrable.add ?_ (intervalIntegrable_of_mem_bounded (S := ExactSet)
        (U := V) ht.1 hVb (fun s hs => ztraj.input s (hsubI hs))
        (ztraj.meas.mono_measure (Measure.restrict_mono hsubI le_rfl)))
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      exact (hAc.mono hsubI).integrableOn_Icc
    · simp only [sys', hsub]
      have h := ztraj.flow t ht
      rw [h]
      exact add_right_comm _ _ _
  refine ⟨sys', _, w, _, traj', fun t ht => ?_, fun t ht => ?_⟩
  · have h : w t ∈ V := ztraj.input t ht
    simpa only [sys', hsub, add_sub_cancel_left] using h
  · show z t + toRealVec xs = x t
    rw [hz t ht, sub_add_cancel]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
