module

public import CORALean.ContDynamics.LinearSys.Operations.ReachRunInput
public import CORALean.ContDynamics.LinearSys.Theorems.IsTrajectoryReachRunNearOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MoveCenterOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ToSetPoint

@[expose] public section

/-!
# The reachable sets under the inputs `B (u + U)` hold the trajectories

Every trajectory from `X` whose input values are `B (u + a)` with `a` in `U` stays in the sets of
`LinearSys.reachRunInput`, wherever the center of `U` is: over step `j` in `Rti`, at its end in
`Rtp`.

## Inputs
* `sys` – linear system
* `B` – input map
* `Δt` – step size
* `X` – start set
* `U` – input set
* `u` – constant input, `none` for zero
* `W` – set of the input values
* `x` – trajectory
* `w` – input signal
* `T` – horizon
* `η` – Taylor order
* `e` – stored exponential of the step
* `ρ` – zonotope order
* `wf` – whether the algorithm is wrapping-free
* `k` – number of later steps

## Hypotheses
* `traj` – trajectory from the start set
* `hWU` – input values from the input set and the constant input
* `hW` – bounded set of input values

## Conclusion
* trajectory in the sets of every step
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.IsCanonicalTrajectory.reachRunInput_outer {sys : LinearSys 𝕋 n} {B : Mat 𝕋 n m}
    {Δt : 𝕋} {X : Zonotope (Vec 𝕋 n)} {U : Zonotope (Vec 𝕋 m)} {u : Option (Vec 𝕋 m)}
    {W : Set (Vec ℝ n)} {x w : ℝ → Vec ℝ n} {T : ℝ}
    (traj : sys.IsCanonicalTrajectory (S := ExactSet) (Set.Icc 0 T) X.toSet W x w)
    (hWU : ∀ v ∈ W, ∃ a ∈ U.toSet, v = toRealMat B *ᵥ (u.elim 0 toRealVec + a))
    (hW : Bornology.IsBounded W) (η : ℕ) (e : Mat 𝕋 n n) (ρ : ℕ) (wf : Bool)
    (k : ℕ) : -- --- CONCL ---
    ∀ L ∈ sys.reachRunInput B Δt η e ρ wf X U u k, ∀ (j : ℕ), ∀ r ∈ L[j]?, ∀ t : ℝ,
      j * toReal Δt ≤ t → t ≤ (j + 1 : ℕ) * toReal Δt → t ≤ T →
        x t ∈ r.Rti.toSet ∧ (t = (j + 1 : ℕ) * toReal Δt → x t ∈ r.Rtp.toSet) := by -- --- PROOF ---
  have image : ∀ (Z : Zonotope (Vec 𝕋 m)) (a : Vec ℝ m), a ∈ Z.toSet →
      toRealMat B *ᵥ a ∈ (Zonotope.mtimes B Z).materialise.toSet := fun Z a ha => by
    rw [Zonotope.materialise_eq]
    exact Zonotope.mtimes_outer B Z ⟨a, ha, rfl⟩
  refine traj.reachRunNear_outer (u₀ := toRealMat B *ᵥ (U.moveCenter u).2.elim 0 toRealVec)
    ?_ ?_ ?_ hW η e ρ wf k
  · intro P hP
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hP
    rw [hv]
    exact image _ _ (by rw [Zonotope.toSet_point]; rfl)
  · intro h
    rw [Option.map_eq_none_iff] at h
    rw [h]
    exact Matrix.mulVec_zero _
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := hWU v hv
    rw [← Matrix.mulVec_sub, add_comm]
    exact image _ _ (U.moveCenter_outer u ha)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
