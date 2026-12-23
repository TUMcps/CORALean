module

public import CORALean.ContDynamics.NonlinearSys.Theorems.IsTrajectoryExtendLinearized
public import CORALean.ContDynamics.NonlinearSys.Theorems.OneStepFloatOuter

@[expose] public section

/-!
# One linearized step holds every shorter run whose field it covers

`NonlinearSys.oneStepFloat_outer` places the runs over the whole step. A run on `[0, T]`, `T ≤ Δt`,
goes on up to `Δt` as a run of the linearized system (`IsTrajectory.extend_linearized`), so it is in
the sets. A stay in a location of a hybrid automaton ends at any time of a step.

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
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic ContSet ContSetLike Matrix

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
  -- the run goes on up to `Δt` for the linearized system, and the sets hold the longer one
  obtain ⟨sys', x', w, y', traj', hin, hx⟩ :=
    traj.extend_linearized A xs (CompactSet.isBounded_toSet V) hT hTΔ hV
  obtain ⟨h1, h2⟩ := (NonlinearSys.oneStepFloat_outer (sys := sys') _ _ hstep).2 traj' hin
  refine ⟨fun t ht => ?_, fun hTe => ?_⟩
  · rw [← hx t ht]; exact h1 t ⟨ht.1, ht.2.trans hTΔ⟩
  · rw [← hx T ⟨hT, le_rfl⟩, hTe]; exact h2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
