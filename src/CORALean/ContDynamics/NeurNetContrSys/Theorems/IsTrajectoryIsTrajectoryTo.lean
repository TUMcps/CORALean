module

public import CORALean.ContDynamics.NeurNetContrSys.Definitions.IsTrajectoryTo
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A run over whole control periods is a run up to their end

`IsTrajectory` over `H` periods gives `IsTrajectoryTo` at `T = H dt`, so that what holds of every
run up to a horizon holds of the runs over whole periods.

## Inputs
* `sys` – the closed-loop system
* `π` – the controller
* `H` – number of periods
* `R₀` – initial set
* `U_ext` – external input set
* `W` – disturbance set
* `x` – run
* `v` – external input signal
* `w` – disturbance signal

## Hypotheses
* `hdt` – the period is positive
* `traj` – the run over `H` periods

## Conclusion
* it is a run on `[0, H dt]`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open ContSetLike ContDynamics

variable {n : ℕ} {P : Type} [ContDynamics P n]
variable {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)]


-- =======================================  MAIN THEOREM  ======================================= --

theorem NeurNetContrSys.IsTrajectory.isTrajectoryTo {sys : NeurNetContrSys P S n}
    {π : Vec ℝ n → Vec ℝ sys.m} {H : ℕ} {R₀ : S n} {U_ext : Set (Vec ℝ sys.nExt)}
    {W : Set (Vec ℝ (nrOfDisturbances sys.plant))} {x : ℝ → Vec ℝ n} {v : ℝ → Vec ℝ sys.nExt}
    {w : ℝ → Vec ℝ (nrOfDisturbances sys.plant)} (hdt : 0 < sys.dt)
    (traj : sys.IsTrajectory π H R₀ U_ext W x v w) : -- --- CONCL ---
    sys.IsTrajectoryTo π ((H : ℝ) * sys.dt) R₀ U_ext W x v w := by -- --- PROOF ---
  refine ⟨traj.init, fun i hi => ?_⟩
  have hiH : i < H := by exact_mod_cast lt_of_mul_lt_mul_right hi hdt.le
  -- a period that starts before the end is whole
  have h1 : (i : ℝ) + 1 ≤ H := by exact_mod_cast hiH
  rw [min_eq_left (by nlinarith)]
  exact traj.flow i hiH

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
