module

public import CORALean.ContDynamics.NonlinearSys.Operations.CheckInvariant
public import CORALean.ContDynamics.NonlinearSys.Theorems.ReachAlgFloatOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MemToSetIffContainsAt
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
# An accepted invariant holds for every run

## Inputs
* `fm` – float Hessian model
* `sys` – system
* `alg` – abstraction algorithm
* `params` – reachability parameters
* `options` – reachability options
* `C` – rows of the invariant
* `d` – their offsets

## Hypotheses
* `h` – model encloses system
* `hrun` – the check accepts

## Conclusion
* every run satisfies `C x(t) ≤ d` on the whole horizon
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m k : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Every point of an accepted set satisfies the rows. -/
private theorem NonlinearSys.aux_checkBelow_sound {C : Fin k → Fin n → ℚ} {d : Fin k → ℚ}
    {Z : Zonotope (Vec 𝕋 n)} (h : NonlinearSys.step_checkBelow C d Z = true) : -- --- CONCL ---
    ∀ z ∈ Z.toSet, ∀ i, (∑ j, (C i j : ℝ) * z j) ≤ d i := by -- --- PROOF ---
  intro z hz i
  obtain ⟨β, hβ, e, he, hzj⟩ := Zonotope.mem_toSet_iff_containsAt.mp hz
  -- the accepted inequality, over ℝ
  have hi := (Rat.cast_le (K := ℝ)).mpr ((of_decide_eq_true h) i)
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sum, Rat.cast_abs, Rat.cast_max,
    ToRat.toReal_toRat] at hi
  -- the value of the row: center, generators, error
  have hsplit : ∑ j, (C i j : ℝ) * z j
      = ∑ j, (C i j : ℝ) * toReal (Z.c j) + ∑ g, (∑ j, (C i j : ℝ) * toReal (Z.G g j)) * β g
        + ∑ j, (C i j : ℝ) * e j := by
    have hsum : ∑ g, (∑ j, (C i j : ℝ) * toReal (Z.G g j)) * β g
        = ∑ j, (C i j : ℝ) * ∑ g, toReal (Z.G g j) * β g := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hzj j]; ring
  have hgen : ∑ g, (∑ j, (C i j : ℝ) * toReal (Z.G g j)) * β g
      ≤ ∑ g, |∑ j, (C i j : ℝ) * toReal (Z.G g j)| := by
    refine Finset.sum_le_sum fun g _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hβ g)
  have herr : ∑ j, (C i j : ℝ) * e j
      ≤ ∑ j, |(C i j : ℝ)| * max |toReal (Z.I_error.inf j)| |toReal (Z.I_error.sup j)| := by
    refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_max_abs_abs (he j).1 (he j).2) (abs_nonneg _)
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

/-- Where `fm` encloses `sys`, an accepted check proves the invariant for every run. -/
theorem NonlinearSys.FloatHessModel.Encloses.checkInvariant_sound
    {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys : NonlinearSys n m} (h : fm.Encloses sys)
    {alg : NonlinearSys.LinReachAlg}
    {params : Reach.InputParams (Zonotope (Vec 𝕋 n)) (Zonotope (Vec 𝕋 m)) ℚ}
    {options : LinearSys.ReachFloatOptions 𝕋} {C : Fin k → Fin n → ℚ} {d : Fin k → ℚ}
    (hrun : fm.checkInvariant alg params options C d = some true) : -- --- CONCL ---
    ∀ {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
      sys.IsTrajectory (S := ExactSet) (Set.Icc 0 ((params.tFinal : ℝ) - params.tStart))
        params.X₀.toSet params.U.toSet x u y →
      ∀ t ∈ Set.Icc 0 ((params.tFinal : ℝ) - params.tStart), ∀ i,
        (∑ j, (C i j : ℝ) * x t j) ≤ d i := by -- --- PROOF ---
  intro x u y traj t ht i
  simp only [NonlinearSys.FloatHessModel.checkInvariant, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at hrun
  obtain ⟨Rs, hRs, hpure⟩ := hrun
  simp only [pure, Option.some.injEq, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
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
  exact NonlinearSys.aux_checkBelow_sound (hall _ (List.getElem_mem hj')) _
    (hout traj j hj' t hjt) i

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
