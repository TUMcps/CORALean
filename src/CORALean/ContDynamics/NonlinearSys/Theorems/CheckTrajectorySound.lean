module

public import CORALean.ContDynamics.NonlinearSys.Operations.CheckTrajectory
public import CORALean.ContDynamics.NonlinearSys.Definitions.IsChain
public import CORALean.ContSet.Zonotope.Float.Theorems.MemToSetIffContainsAt
public import CORALean.ContSet.Zonotope.Float.Theorems.ToSetPoint
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachFloatOuter
public import CORALean.ContDynamics.NonlinearSys.Theorems.Restrict
public import CORALean.ContDynamics.NonlinearSys.Theorems.Shift

@[expose] public section

/-!
# An accepted trajectory is within the tolerance of the exact solution

`IsChain` says which states the exact system has at the ends of the segments. Whatever such a chain
from a point of the start set is, an accepted `checkTrajectory` puts each of its states within `tol`
of the simulated one.

## Inputs
* `fm` – float Hessian model
* `sys` – system
* `alg` – abstraction algorithm
* `η` – Taylor terms of each step
* `ρ` – zonotope order of each step
* `steps` – steps per segment
* `tol` – tolerance

## Hypotheses
* `h` – model encloses system

## Conclusion
* every state of a chain is within `tol` of the simulated state of its segment
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A point of an accepted set is within `tol` of the state. -/
private theorem NonlinearSys.aux_checkNear_sound {tol : ℚ} {x : Vec 𝕋 n} {Z : Zonotope (Vec 𝕋 n)}
    (h : NonlinearSys.step_checkNear tol x Z = true) : -- --- CONCL ---
    ∀ z ∈ Z.toSet, ∀ i, |z i - toReal (x i)| ≤ (tol : ℝ) := by -- --- PROOF ---
  intro z hz i
  obtain ⟨β, hβ, e, he, hzi⟩ := Zonotope.mem_toSet_iff_containsAt.mp hz
  -- the accepted inequality, over ℝ
  have hi := (of_decide_eq_true h) i
  have hcast := (Rat.cast_le (K := ℝ)).mpr hi
  push_cast [ToRat.toReal_toRat] at hcast
  -- the generators and the error box are at most their absolute values
  have hsum : |∑ k, toReal (Z.G k i) * β k| ≤ ∑ k, |toReal (Z.G k i)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hβ k)
  have herr : |e i| ≤ max |toReal (Z.I_error.inf i)| |toReal (Z.I_error.sup i)| :=
    abs_le_max_abs_abs (he i).1 (he i).2
  have hsplit : z i - toReal (x i)
      = (toReal (Z.c i) - toReal (x i)) + (∑ k, toReal (Z.G k i) * β k) + e i := by
    rw [hzi i]; ring
  rw [hsplit]
  refine le_trans ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) ?_
  linarith

/-- `k` successful steps: every run from `R` ends in the returned set. -/
private theorem NonlinearSys.FloatHessModel.Encloses.aux_pointRunFloat_outer
    {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys : NonlinearSys n m} (h : fm.Encloses sys)
    {alg : NonlinearSys.LinReachAlg} {U : Zonotope (Vec 𝕋 m)}
    {options : LinearSys.ReachFloatOptions 𝕋} : -- --- CONCL ---
    ∀ (k : ℕ) {R Rt : Zonotope (Vec 𝕋 n)}, fm.step_pointRunFloat alg U options k R = some Rt →
      ∀ {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
        sys.IsTrajectory (S := ExactSet) (Set.Icc 0 ((k : ℝ) * toReal options.Δt))
          R.toSet U.toSet x u y → x ((k : ℝ) * toReal options.Δt) ∈ Rt.toSet := by -- --- PROOF ---
  intro k
  induction k with
  | zero =>
    intro R Rt hR x u y traj
    simp only [NonlinearSys.FloatHessModel.step_pointRunFloat, Option.some.injEq] at hR
    subst hR
    simpa using traj.init
  | succ k ih =>
    intro R Rt hR x u y traj
    simp only [NonlinearSys.FloatHessModel.step_pointRunFloat, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hR
    obtain ⟨⟨Rτ, R₁⟩, hstep, hrest⟩ := hR
    obtain ⟨hΔt, hout⟩ := h.linReachFloat_outer _ _ hstep
    set Δt := toReal options.Δt
    -- the first step, on its own window
    have hsub : Set.Icc 0 Δt ⊆ Set.Icc 0 (((k + 1 : ℕ) : ℝ) * Δt) := fun s hs =>
      ⟨hs.1, le_trans hs.2 (by push_cast; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])⟩
    have hend := (hout (traj.restrict hsub)).2
    -- the run re-anchored at `Δt`, from where the first step left it
    have hmaps : Set.MapsTo (fun s => Δt + s) (Set.Icc 0 ((k : ℝ) * Δt))
        (Set.Icc 0 (((k + 1 : ℕ) : ℝ) * Δt)) := fun s hs =>
      ⟨by linarith [hs.1], by push_cast; linarith [hs.2]⟩
    have shifted := traj.shift (R₀' := R₁.toSet) hmaps (hsub ⟨hΔt.le, le_rfl⟩) hend
    have key := ih hrest shifted
    have htime : Δt + (k : ℝ) * Δt = ((k + 1 : ℕ) : ℝ) * Δt := by push_cast; ring
    rwa [htime] at key


-- =======================================  MAIN THEOREM  ======================================= --

/-- Where `fm` encloses `sys`, the states of an accepted trajectory are within `tol` of those of
the exact system from the same point, under the same inputs. -/
theorem NonlinearSys.FloatHessModel.Encloses.checkTrajectory_sound
    {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys : NonlinearSys n m} (h : fm.Encloses sys)
    {alg : NonlinearSys.LinReachAlg} {η ρ steps : ℕ} {tol : ℚ} : -- --- CONCL ---
    ∀ (segs : List (NonlinearSys.TrajSegment 𝕋 n m)) {R : Zonotope (Vec 𝕋 n)},
      fm.checkTrajectory alg η ρ steps tol R segs = some true →
      ∀ {z : Vec ℝ n}, z ∈ R.toSet → ∀ {ends : List (Vec ℝ n)},
        sys.IsChain steps segs z ends →
        List.Forall₂ (fun s e => ∀ i, |e i - toReal (s.x i)| ≤ (tol : ℝ))
          segs ends := by -- --- PROOF ---
  intro segs
  induction segs with
  | nil =>
    intro R _ z _ ends hc
    rw [show ends = [] from hc]
    exact List.Forall₂.nil
  | cons s segs ih =>
    intro R hrun z hz ends ⟨x, u, y, e, rest, traj, he, hends, hc⟩
    simp only [NonlinearSys.FloatHessModel.checkTrajectory, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hrun
    obtain ⟨Rt, hRt, ok, hok, hpure⟩ := hrun
    simp only [pure, Option.some.injEq, Bool.and_eq_true] at hpure
    obtain ⟨hnear, rfl⟩ := hpure
    -- the segment as a run from its start set, which is the last end set or the restart point
    have traj' : sys.IsTrajectory (S := ExactSet) (Set.Icc 0 ((steps : ℝ) * toReal s.Δt))
        (s.restart.elim R Zonotope.point).toSet (Zonotope.point s.u).toSet x u y := by
      refine { traj with init := ?_, input := fun t ht => ?_ }
      · have h0 : x 0 = s.restart.elim z toRealVec := traj.init
        show x 0 ∈ (s.restart.elim R Zonotope.point).toSet
        rcases hr : s.restart with _ | p
        · simpa [hr, h0] using hz
        · rw [h0, hr]
          show toRealVec p ∈ (Zonotope.point p).toSet
          rw [Zonotope.toSet_point]; exact rfl
      · have hu : u t = toRealVec s.u := traj.input t ht
        show u t ∈ (Zonotope.point s.u).toSet
        rw [hu, Zonotope.toSet_point]; exact rfl
    -- the end of the segment is in the set that was checked
    have hmem : e ∈ Rt.toSet := he ▸ h.aux_pointRunFloat_outer steps hRt traj'
    rw [hends]
    exact List.Forall₂.cons (NonlinearSys.aux_checkNear_sound hnear e hmem) (ih hok hmem hc)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
