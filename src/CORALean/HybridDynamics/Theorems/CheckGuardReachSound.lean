module

public import CORALean.HybridDynamics.Operations.CheckGuardReach
public import CORALean.HybridDynamics.Theorems.CheckGuardCutSound
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses
public import CORALean.ContDynamics.NonlinearSys.Theorems.ReachAlgFloatOuter
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
# An accepted guard set holds every state of every run that meets the hyperplane

## Inputs
* `fm` – float Hessian model
* `sys` – the system that it encloses
* `alg` – abstraction algorithm
* `params` – reachability parameters
* `options` – reachability options
* `tol` – tolerance
* `a` – normal of the hyperplane
* `c` – center of the claimed enclosure
* `d` – offset of the hyperplane
* `G` – its generators

## Hypotheses
* `h` – `fm` encloses `sys`
* `hrun` – the check accepts

## Conclusion
* every state `x(t)` with `a x(t) = d` of a run from the start set up to the final time is within
  `tol` of a point `c + G β` with `|β| ≤ 1` in every coordinate
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m p : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- Where `fm` encloses `sys`, an accepted guard set holds the runs on the hyperplane. -/
theorem NonlinearSys.FloatHessModel.Encloses.checkGuardReach_sound
    {fm : NonlinearSys.FloatHessModel 𝕋 (n + 1) m} {sys : NonlinearSys (n + 1) m}
    (h : fm.Encloses sys) {alg : NonlinearSys.LinReachAlg}
    {params : Reach.InputParams (Zonotope (Vec 𝕋 (n + 1))) (Zonotope (Vec 𝕋 m)) ℚ}
    {options : LinearSys.ReachFloatOptions 𝕋} {tol : ℚ} {a c : Fin (n + 1) → ℚ} {d : ℚ}
    {G : Fin p → Fin (n + 1) → ℚ}
    (hrun : fm.checkGuardReach alg params options tol a d c G = some true) : -- --- CONCL ---
    ∀ {x : ℝ → Vec ℝ (n + 1)} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
      sys.IsTrajectory (S := ExactSet) (Set.Icc 0 ((params.tFinal : ℝ) - params.tStart))
        params.X₀.toSet params.U.toSet x u y →
      ∀ t ∈ Set.Icc 0 ((params.tFinal : ℝ) - params.tStart),
        (∑ j, (a j : ℝ) * x t j) = d →
        ∃ β : Fin p → ℝ, (∀ k, |β k| ≤ 1) ∧
          ∀ i, |x t i - ((c i : ℝ) + ∑ k, (G k i : ℝ) * β k)| ≤ tol := by -- --- PROOF ---
  intro x u y traj t ht ha
  simp only [NonlinearSys.FloatHessModel.checkGuardReach, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at hrun
  obtain ⟨Rs, hRs, hpure⟩ := hrun
  simp only [pure, Option.some.injEq, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.isEmpty_eq_false_iff] at hpure
  obtain ⟨⟨hpos, hne⟩, hall⟩ := hpure
  have hΔt : 0 < toReal options.Δt := by
    rw [← ToRat.toReal_toRat]; exact_mod_cast hpos
  obtain ⟨N, hN, hlen, hout⟩ := h.reachAlgFloat_outer Rs hRs
  set Δt := toReal options.Δt
  -- the window that holds the time `t`: the last one at the final time
  have hT : t ≤ (N : ℝ) * Δt := hN ▸ ht.2
  have hNpos : 0 < N := hlen ▸ List.length_pos_iff.mpr hne
  obtain ⟨j, hj, hjt⟩ : ∃ j < N, t ∈ Set.Icc ((j : ℝ) * Δt) (((j : ℝ) + 1) * Δt) := by
    have hfloor : (⌊t / Δt⌋₊ : ℝ) * Δt ≤ t :=
      (le_div_iff₀ hΔt).mp (Nat.floor_le (div_nonneg ht.1 hΔt.le))
    have hnext : t < ((⌊t / Δt⌋₊ : ℝ) + 1) * Δt :=
      (div_lt_iff₀ hΔt).mp (Nat.lt_floor_add_one _)
    rcases lt_or_ge ⌊t / Δt⌋₊ N with hlt | hge
    · exact ⟨_, hlt, hfloor, hnext.le⟩
    refine ⟨N - 1, by omega, ?_, ?_⟩
    · have : ((N - 1 : ℕ) : ℝ) ≤ (⌊t / Δt⌋₊ : ℝ) := by exact_mod_cast (by omega : N - 1 ≤ ⌊t / Δt⌋₊)
      exact (mul_le_mul_of_nonneg_right this hΔt.le).trans hfloor
    · have : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast (by omega : N - 1 + 1 = N)
      rw [this]; exact hT
  have hj' : j < Rs.length := hlen ▸ hj
  exact HybridAutomaton.checkGuardCut_sound hall _ (List.getElem_mem hj') _
    (hout traj j hj' t hjt) ha

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
