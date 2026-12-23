module

public import CORALean.ContDynamics.NeurNetContrSys.NeurNetContrSys

@[expose] public section

/-!
# The runs of a closed loop up to a horizon

`IsTrajectory` without whole control periods: a run on `[0, T]` samples the state at every `i dt`
before `T` and holds the network's output for `dt`, or up to `T` in the last period. At `T = H dt`
these are the runs over `H` periods (`IsTrajectory.isTrajectoryTo`).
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


-- ========================================  MAIN TYPE  ========================================= --

/-- The run on `[0, T]` from `R₀`: from every `i dt < T` on, for `dt` or up to `T`, a run of the
plant under the held `π(x(i dt))`, an external input `v` in `U_ext` and a disturbance in `W`. -/
structure NeurNetContrSys.IsTrajectoryTo (sys : NeurNetContrSys P S n)
    (π : Vec ℝ n → Vec ℝ sys.m) (T : ℝ) (R₀ : S n)
    (U_ext : Set (Vec ℝ sys.nExt)) (W : Set (Vec ℝ (nrOfDisturbances sys.plant)))
    (x : ℝ → Vec ℝ n) (v : ℝ → Vec ℝ sys.nExt)
    (w : ℝ → Vec ℝ (nrOfDisturbances sys.plant)) : Prop where
  init : x 0 ∈ toSet R₀
  flow (i : ℕ) (hi : (i : ℝ) * sys.dt < T) :
    ContDynamics.IsTrajectory sys.plant (Set.Icc 0 (min sys.dt (T - (i : ℝ) * sys.dt))) Set.univ
      (sys.inputSet {π (x ((i : ℝ) * sys.dt))} U_ext) W
      (fun t => x ((i : ℝ) * sys.dt + t))
      (fun t => sys.input (π (x ((i : ℝ) * sys.dt))) (v ((i : ℝ) * sys.dt + t)))
      (fun t => w ((i : ℝ) * sys.dt + t))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
