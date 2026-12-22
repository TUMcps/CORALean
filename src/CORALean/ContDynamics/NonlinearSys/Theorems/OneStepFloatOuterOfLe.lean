module

public import CORALean.ContDynamics.LinearSys.Theorems.IsFlowExtend
public import CORALean.ContDynamics.NonlinearSys.Theorems.OneStepFloatOuter

@[expose] public section

/-!
# One linearized step holds every shorter run whose field it covers

`NonlinearSys.oneStepFloat_outer` places the runs over the whole step. A run on `[0, T]`, `T ≤ Δt`,
of a nonlinear system need not go on up to `Δt`, but in `x - x✱` it is a flow of `δ̇ = A δ + ũ`,
`ũ ∈ V`, which does (`LinearSys.IsFlow.extend`). The longer flow is a run of the system
`f(z, w) = A(z - x✱) + w`, so it is in the sets, and it is `x` on `[0, T]`. A stay in a location of
a hybrid automaton ends at any time of a step.

## Inputs
* `sys` – system
* `A` – state matrix
* `xs` – expansion point
* `V` – input zonotope
* `R` – start zonotope
* `options` – reachability options
* `step` – linear step

## Hypotheses
* none

## Conclusion
* a successful step encloses every run, no longer than the step, whose field stays in the input
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic ContSet ContSetLike Matrix MeasureTheory

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- Every run on `[0, T]`, `T ≤ Δt`, from `R` whose `f(x, u) - A(x - x✱)` stays in `V` is in `R(τ)`,
and in `R(t₁)` at `T = Δt`. -/
theorem NonlinearSys.oneStepFloat_outer_of_le {sys : NonlinearSys n m} {A : Mat 𝕋 n n}
    {xs : Vec 𝕋 n} {V R : Zonotope (Vec 𝕋 n)} {options : LinearSys.ReachFloatOptions 𝕋}
    {step : NonlinearSys.LinearStep} : -- --- CONCL ---
    ∀ Rτ Rt, (Rτ, Rt) ∈ NonlinearSys.oneStepFloat A xs V R options step →
      ∀ {T : ℝ} {U : Set (Vec ℝ m)} {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
        0 ≤ T → T ≤ toReal options.Δt →
        sys.IsTrajectory (S := ExactSet) (Set.Icc 0 T) R.toSet U x u y →
        (∀ t ∈ Set.Icc 0 T,
          sys.f (x t) (u t) - Scalar.toRealMat A *ᵥ (x t - toRealVec xs) ∈ V.toSet) →
        (∀ t ∈ Set.Icc 0 T, x t ∈ Rτ.toSet) ∧
          (T = toReal options.Δt → x T ∈ Rt.toSet) := by -- --- PROOF ---
  intro Rτ Rt hstep T U x u y hT hTΔ traj hV
  -- `δ = x - x✱` is a flow of the linearized system, and goes on up to `Δt`
  have hflow : (LinearSys.canonicalFloat A : LinearSys 𝕋 n).IsFlow V.toSet T
      (fun t => x t - toRealVec xs) :=
    ⟨_, traj.linearize_sub (lsys := LinearSys.canonicalFloat A) measurableSet_Icc
      (Set.mem_singleton _) hV⟩
  obtain ⟨z, ⟨w, ztraj⟩, hz⟩ := hflow.extend (CompactSet.isBounded_toSet V) hT hTΔ
  -- `z + x✱` is a run of `f(z, w) = A(z - x✱) + w`
  let sys' : NonlinearSys n n :=
    ⟨fun p w => Scalar.toRealMat A *ᵥ (p - toRealVec xs) + w, 0, fun _ _ => 0⟩
  have hsub : ∀ s, z s + toRealVec xs - toRealVec xs = z s := fun s => add_sub_cancel_right _ _
  have hAc : ContinuousOn (fun s => Scalar.toRealMat A *ᵥ z s) (Set.Icc 0 (toReal options.Δt)) :=
    (Matrix.mulVecLin (Scalar.toRealMat A)).continuous_of_finiteDimensional.comp_continuousOn
      ztraj.cont
  have hmeas : AEStronglyMeasurable (fun s => Scalar.toRealMat A *ᵥ z s + w s)
      (volume.restrict (Set.Icc 0 (toReal options.Δt))) :=
    (hAc.aestronglyMeasurable measurableSet_Icc).add ztraj.meas
  have hz0 : z 0 = x 0 - toRealVec xs := hz 0 ⟨le_rfl, hT⟩
  have traj' : sys'.IsTrajectory (S := ExactSet) (Set.Icc 0 (toReal options.Δt)) R.toSet V.toSet
      (fun t => z t + toRealVec xs) w (fun _ => 0) := by
    refine ⟨?_, ztraj.input, ?_, fun t ht => ?_, ztraj.cont.add continuousOn_const,
      fun t ht => ?_, fun _ _ => rfl⟩
    · show z 0 + _ ∈ _
      rw [hz0, sub_add_cancel]; exact traj.init
    · simpa only [sys', hsub] using hmeas
    · -- a continuous part and a bounded measurable one
      simp only [sys', hsub]
      have hsubI : Set.Icc 0 t ⊆ Set.Icc 0 (toReal options.Δt) := Set.Icc_subset_Icc_right ht.2
      refine IntervalIntegrable.add ?_ (intervalIntegrable_of_mem_bounded (S := ExactSet)
        (U := V.toSet) ht.1 (CompactSet.isBounded_toSet V) (fun s hs => ztraj.input s (hsubI hs))
        (ztraj.meas.mono_measure (Measure.restrict_mono hsubI le_rfl)))
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      exact (hAc.mono hsubI).integrableOn_Icc
    · simp only [sys', hsub]
      have h := ztraj.flow t ht
      rw [h]
      exact add_right_comm _ _ _
  -- the sets hold it, and it is `x` on `[0, T]`
  obtain ⟨h1, h2⟩ := (NonlinearSys.oneStepFloat_outer (sys := sys') _ _ hstep).2 traj'
    fun t ht => by
      have h : w t ∈ V.toSet := ztraj.input t ht
      simpa only [sys', hsub, add_sub_cancel_left] using h
  have hx : ∀ t ∈ Set.Icc 0 T, z t + toRealVec xs = x t := fun t ht => by
    rw [hz t ht, sub_add_cancel]
  refine ⟨fun t ht => ?_, fun hTe => ?_⟩
  · rw [← hx t ht]; exact h1 t ⟨ht.1, ht.2.trans hTΔ⟩
  · rw [← hx T ⟨hT, le_rfl⟩]
    have := h2
    rwa [← hTe] at this

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
