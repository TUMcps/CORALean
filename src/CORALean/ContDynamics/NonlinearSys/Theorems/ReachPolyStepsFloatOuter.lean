module

public import CORALean.ContDynamics.NonlinearSys.Operations.ReachPolyStepsFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachPolyFloatOuter
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachPolyLoopFloatOuter
public import CORALean.ContDynamics.NonlinearSys.Theorems.Restrict
public import CORALean.ContDynamics.NonlinearSys.Theorems.Shift

@[expose] public section

/-!
# The fixed steps from a polynomial zonotope hold every run

By induction on the number of steps: a step holds every run from its start set over its window and
at its end, reduced (`linReachPolyFloat_outer`) or not (`linReachPolyLoopFloat_outer`), and a run
re-anchored at the step's end is a run from the next start set (`IsTrajectory.shift`).

## Inputs
* `fm` – float Hessian model
* `sys` – system
* `U` – input zonotope
* `options` – step size, Taylor order, zonotope order
* `enlarge` – factor of the error loop
* `fuel` – bound on the error loop
* `maxError` – largest admitted error
* `order` – order of the merged columns
* `tensor3` – orders of a third-order step

## Hypotheses
* `h` – model encloses system

## Conclusion
* a run from the start set on `[0, k Δt]` lies in step `j`'s set over the step at the times
  `[j Δt, (j + 1) Δt]`, and in its end set at `(j + 1) Δt`; there are `k` steps
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- One step holds every run over it, reduced or not. -/
private theorem aux_step {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys : NonlinearSys n m}
    (h : fm.Encloses sys) {U : Zonotope (Vec 𝕋 m)} {options : LinearSys.ReachFloatOptions 𝕋}
    {enlarge : 𝕋} {fuel : ℕ} {maxError : Option (Vec 𝕋 n)}
    {order : ℕ → Array (Array ℕ) → Array ℕ} {tensor3 : Option (ℕ × ℕ)} {reduce : Bool}
    {R : PolyZonotope (Vec 𝕋 n)} {abstrerr : Vec 𝕋 n} {s : NonlinearSys.PolyReachStep 𝕋 n}
    (hs : NonlinearSys.step_polyReach fm U options enlarge fuel maxError order tensor3 reduce R
      abstrerr = some s) : -- --- CONCL ---
    0 < toReal options.Δt ∧ ∀ {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
      sys.IsTrajectory (S := ExactSet) (Set.Icc 0 (toReal options.Δt)) R.toSet U.toSet x u y →
      (∀ t ∈ Set.Icc 0 (toReal options.Δt), x t ∈ s.Rτ.toSet) ∧
        x (toReal options.Δt) ∈ s.R.toSet := by -- --- PROOF ---
  unfold NonlinearSys.step_polyReach at hs
  split_ifs at hs
  -- the reduced sets hold what the computed ones do
  · obtain ⟨⟨S, Ti, Tp⟩, hS, rfl⟩ := Option.map_eq_some_iff.mp hs
    simp only [PolyZonotope.materialise_eq]
    exact h.linReachPolyFloat_outer _ _ _ hS
  · obtain ⟨S, hS, rfl⟩ := Option.map_eq_some_iff.mp hs
    simp only [PolyZonotope.materialise_eq]
    exact h.linReachPolyLoopFloat_outer _ _ _ hS


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.FloatHessModel.Encloses.reachPolyStepsFloat_outer
    {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys : NonlinearSys n m} (h : fm.Encloses sys)
    {U : Zonotope (Vec 𝕋 m)} {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋} {fuel : ℕ}
    {maxError : Option (Vec 𝕋 n)} {order : ℕ → Array (Array ℕ) → Array ℕ}
    {tensor3 : Option (ℕ × ℕ)} : -- --- CONCL ---
    ∀ (k : ℕ) {reduce : Bool} {R : PolyZonotope (Vec 𝕋 n)} {abstrerr : Vec 𝕋 n}
      {ss : List (NonlinearSys.PolyReachStep 𝕋 n)},
      fm.reachPolyStepsFloat U options enlarge fuel maxError order tensor3 reduce k R abstrerr
          = some ss →
      ss.length = k ∧ ∀ {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
        sys.IsTrajectory (S := ExactSet) (Set.Icc 0 (k * toReal options.Δt)) R.toSet U.toSet
          x u y →
        ∀ (j : ℕ) (hj : j < ss.length),
          (∀ t ∈ Set.Icc (j * toReal options.Δt) ((j + 1) * toReal options.Δt),
            x t ∈ ss[j].Rτ.toSet) ∧
            x ((j + 1) * toReal options.Δt) ∈ ss[j].R.toSet := by -- --- PROOF ---
  intro k
  -- induction on the number of steps, for every start set
  induction k with
  | zero =>
    intro reduce R abstrerr ss hrun
    simp only [NonlinearSys.FloatHessModel.reachPolyStepsFloat, Option.some.injEq] at hrun
    subst hrun
    exact ⟨rfl, fun _ j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    intro reduce R abstrerr ss hrun
    simp only [NonlinearSys.FloatHessModel.reachPolyStepsFloat, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hrun
    obtain ⟨s, hs, rest, hrest, hpure⟩ := hrun
    simp only [pure, Option.some.injEq] at hpure
    subst hpure
    -- the first step, and the others from where it ends
    obtain ⟨hΔ, hstep⟩ := aux_step h hs
    obtain ⟨hlen, hind⟩ := ih hrest
    refine ⟨by simp [hlen], fun {x u y} traj j hj => ?_⟩
    set Δ := toReal options.Δt with hΔdef
    have hk : (0 : ℝ) ≤ k * Δ := mul_nonneg (Nat.cast_nonneg k) hΔ.le
    have hsum : ((k + 1 : ℕ) : ℝ) * Δ = Δ + k * Δ := by push_cast; ring
    have hsub : Set.Icc (0 : ℝ) Δ ⊆ Set.Icc 0 (((k + 1 : ℕ) : ℝ) * Δ) :=
      fun r hr => ⟨hr.1, le_trans hr.2 (by rw [hsum]; linarith)⟩
    obtain ⟨hwin, hend⟩ := hstep (traj.restrict hsub)
    cases j with
    | zero => exact ⟨fun t ht => hwin t (by simpa using ht), by simpa using hend⟩
    | succ j =>
      -- the run re-anchored at the end of the first step
      have hmaps : Set.MapsTo (fun r => Δ + r) (Set.Icc 0 (k * Δ))
          (Set.Icc 0 (((k + 1 : ℕ) : ℝ) * Δ)) :=
        fun r hr => ⟨by linarith [hr.1], by rw [hsum]; linarith [hr.2]⟩
      have shifted := traj.shift (R₀' := s.R.toSet) hmaps (hsub ⟨hΔ.le, le_rfl⟩) hend
      have hj' : j < rest.length := by simpa using hj
      obtain ⟨hi, he⟩ := hind shifted j hj'
      -- both claims at the shifted times
      refine ⟨fun t ht => ?_, ?_⟩
      · have key := hi (t - Δ) ⟨?_, ?_⟩
        · simpa using key
        · have := ht.1
          push_cast at this
          linarith
        · have := ht.2
          push_cast at this
          linarith
      · have ht : Δ + (j + 1) * Δ = (((j + 1 : ℕ) : ℝ) + 1) * Δ := by push_cast; ring
        rw [← ht]
        exact he

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
