module

public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.AdmissibleOrderFloat
public import CORALean.ContDynamics.LinearSys.Operations.OneStepMoved
public import CORALean.ContDynamics.LinearSys.Theorems.OneStepFloatTimeIntervalOuter
public import CORALean.ContDynamics.LinearSys.Theorems.OneStepFloatTimePointOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MoveCenterOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ZeroMemOfIsCentered

@[expose] public section

/-!
# One step from an input set off the origin holds the state

With the center of the input set moved, the set holds `0` and the theorems of the step apply: the
state lies in the time-interval set at every time of the step and in the time-point set at its end,
wherever the input set is.

## Inputs
* `sys` – linear system
* `Δt` – step length
* `η` – Taylor order
* `X` – start set
* `U` – input set
* `W` – set of the input values
* `x` – trajectory
* `w` – input signal
* `u` – constant input

## Hypotheses
* `traj` – trajectory from the start set
* `hWU` – input values around the constant one
* `hW` – bounded set of input values

## Conclusion
* the state lies in the sets of the step
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The moved constant input of a given one, over the reals. -/
private theorem aux_some (U : Zonotope (Vec 𝕋 n)) (u : Vec 𝕋 n) :
    (U.moveCenter (some u)).2.elim (0 : Vec ℝ n) toRealVec =
      toRealVec ((U.moveCenter (some u)).2.getD u) := by
  rw [Zonotope.moveCenter]
  split_ifs <;> rfl


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.IsCanonicalTrajectory.oneStepMoved_outer {sys : LinearSys 𝕋 n} {Δt : 𝕋}
    {η : ℕ}
    {X U : Zonotope (Vec 𝕋 n)} {W : Set (Vec ℝ n)} {x w : ℝ → Vec ℝ n} {u : Vec 𝕋 n}
    (traj : sys.IsCanonicalTrajectory (S := ExactSet) (Set.Icc 0 (toReal Δt)) X.toSet W x w)
    (hWU : ∀ v ∈ W, v - toRealVec u ∈ U.toSet) (hW : Bornology.IsBounded W) : -- --- CONCL ---
    ∀ R ∈ sys.oneStepMoved X U u Δt η, x (toReal Δt) ∈ R.Rtp.toSet ∧
      ∀ t, 0 ≤ t → t ≤ toReal Δt → x t ∈ R.Rti.toSet := by -- --- PROOF ---
  intro R hR
  simp only [oneStepMoved, Option.mem_def] at hR
  split_ifs at hR with hc
  cases hR
  obtain ⟨hΔ, h2, ho, hc⟩ := hc
  -- the checks are the conditions of the step's theorems
  have hΔt : 0 < toReal Δt := toReal_zero.symm.trans_lt (toReal_lt_of_ltStrict hΔ)
  obtain ⟨η', ho⟩ := Option.isSome_iff_exists.mp ho
  have hη : sys.IsOrderAdmissibleFloat Δt Δt η := by
    have he : η' = η := by
      have := List.mem_of_find?_eq_some ho
      simpa using this
    exact ⟨h2, he ▸ (MatExp.admissibleOrder_spec η' ho).1⟩
  have h : ∀ v ∈ W, v - toRealVec ((U.moveCenter (some u)).2.getD u) ∈
      (U.moveCenter (some u)).1.toSet := fun v hv => by
    have := U.moveCenter_outer (some u) (hWU v hv)
    rwa [Option.elim, sub_add_cancel, aux_some] at this
  exact ⟨traj.oneStepFloat_timePoint_outer hΔt hη h hW, fun t h0 h1 =>
    traj.oneStepFloat_timeInterval_outer hΔt hη (Zonotope.zero_mem_of_isCentered hc) h0 h1 h hW⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
