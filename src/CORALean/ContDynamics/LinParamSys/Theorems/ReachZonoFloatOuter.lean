module

public import CORALean.ContDynamics.LinParamSys.Operations.ReachZonoFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.IsConstTrajectoryCanonical
public import CORALean.ContDynamics.LinParamSys.Theorems.ReachFloatOuter
public import CORALean.ContDynamics.LinParamSys.Theorems.ReachZonoBalancedFloatOuter
public import CORALean.ContDynamics.LinParamSys.Theorems.ReachZonoStateFloatOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ToSetPoint

@[expose] public section

/-!
# `LinParamSys.reachZonoFloat` holds every run with a constant parameter

A run fixes `A` and `B`, and its input `B u + sys.c` lies in `V = B U ⊕ c`, so it is a run of the
canonical form at `A` under `V`. The sets are those of the recurrence of [1, Thm. 1] in the given
states (`LinParamSys.reachZonoStateFloat_outer`) or in balanced ones
(`LinParamSys.reachZonoBalancedFloat_outer`), and either holds these runs.

## Inputs
* `sys` – system
* `c` – offset as a float vector
* `params` – reachability parameters with inputs
* `options` – reachability options

## Hypotheses
* `hc` – `c` is the system offset

## Conclusion
* the returned sets hold every constant-parameter run, at the step's end and at every time of it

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

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- The sets `reachZonoFloat` returns hold every constant-parameter run of the system, `Rtp` at the
end of the step and `Rti` at every time of it, under inputs in `params.U` (input coordinates)
anywhere. -/
theorem LinParamSys.reachZonoFloat_outer (sys : LinParamSys 𝕄𝒵[𝕋] n) {c : Vec 𝕋 n}
    (hc : Scalar.toRealVec c = sys.c)
    {params : Reach.InputParams (Zonotope (Vec 𝕋 n)) (Zonotope (Vec 𝕋 sys.m)) ℚ}
    {options : LinearSys.ReachFloatOptions 𝕋} : -- --- CONCL ---
    ∀ Rs ∈ sys.reachZonoFloat c params options,
      ∃ N : ℕ, (N : ℝ) * toReal options.Δt = (params.tFinal : ℝ) - params.tStart ∧
        Rs.length = N ∧ ∀ {A : Mat ℝ n n} {B : Mat ℝ n sys.m} {x : ℝ → Vec ℝ n}
          {u : ℝ → Vec ℝ sys.m},
          sys.IsConstTrajectory (S := 𝒵[𝕋])
            (Set.Icc 0 ((params.tFinal : ℝ) - params.tStart))
            params.X₀ params.U x u A B →
          ∀ (k : ℕ) (hk : k < Rs.length), x (((k : ℝ) + 1) * toReal options.Δt) ∈ Rs[k].Rtp.toSet ∧
            ∀ t ∈ Set.Icc ((k : ℝ) * toReal options.Δt) (((k : ℝ) + 1) * toReal options.Δt),
              x t ∈ Rs[k].Rti.toSet := by -- --- PROOF ---
  intro Rs (h : sys.reachZonoFloat c params options = some Rs)
  obtain ⟨X₀, U, tStart, tFinal⟩ := params
  obtain ⟨⟨Δt, η₀⟩, ρ⟩ := options
  dsimp only at h ⊢
  simp only [LinParamSys.reachZonoFloat, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨N, hN, h⟩ := h
  obtain ⟨hΔt, hNΔt⟩ := Reach.steps_spec_toReal _ hN
  -- the input set of the state space, `B U`, holds the run's combined input
  set V : Zonotope (Vec 𝕋 n) := Mtimes.mtimes (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) sys.B U
    ⊞ Zonotope.point c with hV
  -- either run holds every run of the canonical form
  obtain ⟨hlen, hall⟩ : Rs.length = N ∧ ∀ {A : Mat ℝ n n} {x u : ℝ → Vec ℝ n},
      (LinParamSys.canonical (𝕄 := 𝕄𝒵[𝕋]) sys.A).IsCanonicalConstTrajectory (S := 𝒵[𝕋])
        (Set.Icc 0 ((tFinal : ℝ) - tStart)) X₀ V x u A →
      ∀ (k : ℕ) (hk : k < Rs.length), x (((k : ℝ) + 1) * toReal Δt) ∈ Rs[k].Rtp.toSet ∧
        ∀ t ∈ Set.Icc ((k : ℝ) * toReal Δt) (((k : ℝ) + 1) * toReal Δt),
          x t ∈ Rs[k].Rti.toSet := by
    split at h
    · exact LinParamSys.reachZonoBalancedFloat_outer hΔt hNΔt.le Rs h
    · exact LinParamSys.reachZonoStateFloat_outer hΔt hNΔt.le Rs h
  refine ⟨N, hNΔt, hlen, fun {A B x uIn} trajB => ?_⟩
  -- the run in the canonical form, its input in `V`
  obtain ⟨u, traj⟩ : ∃ u : ℝ → Vec ℝ n, sys.IsCanonicalConstTrajectory (S := 𝒵[𝕋])
      (Set.Icc 0 ((tFinal : ℝ) - tStart)) X₀ V x u A := by
    refine ⟨_, trajB.canonical fun s hs => ?_⟩
    have hBu : B *ᵥ uIn s ∈ (B *ᵥ ·) '' toSet U := ⟨uIn s, trajB.input s hs, rfl⟩
    exact Plus.plus_outer _ _ (Set.add_mem_add
      (Mtimes.mtimes_outer (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) sys.B U
        (Set.mem_iUnion₂.mpr ⟨B, trajB.paramB, hBu⟩))
      (show sys.c ∈ (Zonotope.point c).toSet by
        rw [Zonotope.toSet_point, Set.mem_singleton_iff]; exact hc.symm))
  exact hall ⟨traj.init, traj.input, traj.param, traj.meas, traj.cont, traj.flow⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
