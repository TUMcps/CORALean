module

public import CORALean.ContDynamics.NonlinearSys.Operations.FalsifyTreesFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses
public import CORALean.ContDynamics.NonlinearSys.Theorems.ExistsRunOfRegular
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.Global.LinProg.Certify.Theorems.RefutesBoxSound

@[expose] public section

/-!
# A falsified run exists and violates the specification

Where the certificate holds, the system has a run from `x₀`, one piece per step under the input held
there and each from where the one before ends, and at the end its output is in the unsafe set or out
of the safe one.

## Inputs
* `sys` – system
* `p` – depth of the elementary functions
* `f` – trees of the system
* `g` – trees of the output
* `options` – options of the reach
* `enlarge` – growth of the guess of the linearization error
* `fuel` – bound on the error iteration
* `step` – algorithm of the linear step
* `H` – the rows of the specification's set
* `isUnsafe` – whether the set is to be avoided, else it is the safe one
* `x₀` – start state
* `steps` – the length of every step and the input held over it
* `u` – the input that the output reads at the end

## Hypotheses
* `hf` – the trees denote the system
* `h` – the certificate holds

## Conclusion
* the pieces of the run exist, and the output at the end violates the specification
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSetLike Set MeasureTheory

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m r : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- A stored point is in the zonotope of its box. -/
private theorem aux_point {k : ℕ} (a : Vec 𝕋 k) :
    toRealVec a ∈ (Interval.point a).zonotope.toSet :=
  Interval.zonotope_contains _ (Interval.mem_point a)

/-- The steps from a set have a run from every state in it, which ends in the set after them. -/
private theorem aux_steps {p : ℕ} {f : Fin n → DynExpr 𝕋} {sys : NonlinearSys n m}
    (hf : ∀ x u, sys.f x u = fun i => (f i).eval x u)
    {fm : NonlinearSys.FloatHessModel 𝕋 n m} (hfm : fm.Encloses sys)
    {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋} {fuel : ℕ}
    {step : NonlinearSys.LinearStep} : -- --- CONCL ---
    ∀ (steps : List (𝕋 × Vec 𝕋 m)) (R : Zonotope (Vec 𝕋 n)) (err : Vec 𝕋 n)
      (E : Zonotope (Vec 𝕋 n)),
      NonlinearSys.step_endSet p f fm options enlarge fuel step steps R err = some E →
      ∀ z₀ ∈ R.toSet, ∃ x : ℕ → ℝ → Vec ℝ n, x 0 0 = z₀ ∧
        (∀ (j : ℕ) (hj : j < steps.length),
          sys.IsTrajectory (S := ExactSet) (Icc 0 (toReal steps[j].1)) {x j 0}
            {toRealVec steps[j].2} (x j) (fun _ => toRealVec steps[j].2)
            (fun t => sys.g (x j t) (toRealVec steps[j].2)) ∧
          x (j + 1) 0 = x j (toReal steps[j].1)) ∧
        x steps.length 0 ∈ E.toSet := by -- --- PROOF ---
  intro steps
  induction steps with
  | nil =>
    intro R err E h z₀ hz₀
    obtain rfl := Option.some.inj h
    exact ⟨fun _ _ => z₀, rfl, fun j hj => absurd hj (Nat.not_lt_zero j), hz₀⟩
  | cons s steps ih =>
    obtain ⟨Δt, u⟩ := s
    intro R err E h z₀ hz₀
    simp only [NonlinearSys.step_endSet, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨S, hS, h⟩ := h
    split at h
    swap
    · exact absurd h (by simp)
    rename_i hreg
    simp only [NonlinearSys.step_wider, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_finRange, true_implies] at hreg
    -- the first piece, then the others from its end
    obtain ⟨hΔt, z, hz0, hc, hFc, heq, hend⟩ := NonlinearSys.exists_run_of_regular hf hfm hS rfl
      (fun i => by
        simp only [← ToRat.toReal_toRat]
        exact ⟨by exact_mod_cast (hreg.1 i).1, by exact_mod_cast (hreg.1 i).2⟩) hreg.2
      (aux_point u) hz₀
    obtain ⟨x, hx0, hx, hE⟩ := ih _ _ _ h _ hend
    refine ⟨fun j => Nat.casesOn j z x, hz0, fun j hj => ?_, hE⟩
    cases j with
    | zero =>
      refine ⟨?_, hx0⟩
      exact
        { init := rfl
          input := fun _ _ => rfl
          meas := hFc.aestronglyMeasurable measurableSet_Icc
          integrable := fun τ hτ => (hFc.mono (by
            rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable
          cont := hc
          flow := heq
          output := fun _ _ => rfl }
    | succ j => exact hx j (by simpa using hj)


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.falsifyTreesFloat_sound {sys : NonlinearSys n m} {p : ℕ}
    {f : Fin n → DynExpr 𝕋} (hf : ∀ x u, sys.f x u = fun i => (f i).eval x u)
    {g : Fin r → DynExpr 𝕋} {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋} {fuel : ℕ}
    {step : NonlinearSys.LinearStep} {H : HalfspaceRows 𝕋} {isUnsafe : Bool} {x₀ : Vec 𝕋 n}
    {steps : List (𝕋 × Vec 𝕋 m)} {u : Vec 𝕋 m}
    (h : NonlinearSys.falsifyTreesFloat p f g options enlarge fuel step H isUnsafe x₀ steps u =
      true) : -- --- CONCL ---
    ∃ x : ℕ → ℝ → Vec ℝ n, x 0 0 = toRealVec x₀ ∧
      (∀ (j : ℕ) (hj : j < steps.length),
        sys.IsTrajectory (S := ExactSet) (Icc 0 (toReal steps[j].1)) {x j 0}
          {toRealVec steps[j].2} (x j) (fun _ => toRealVec steps[j].2)
          (fun t => sys.g (x j t) (toRealVec steps[j].2)) ∧
        x (j + 1) 0 = x j (toReal steps[j].1)) ∧
      let y : Vec ℝ r := fun i => (g i).eval (x steps.length 0) (toRealVec u)
      if isUnsafe then y ∈ H.toSet r else y ∉ H.toSet r := by -- --- PROOF ---
  obtain ⟨E, hE, h⟩ := (Option.any_eq_true _ _).mp h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at h
  obtain ⟨x, hx0, hx, hend⟩ := aux_steps hf (NonlinearSys.dynModelFloat_encloses hf) steps _ _ E hE
    _ (aux_point x₀)
  refine ⟨x, hx0, hx, HalfspaceRows.refutesBox_sound h.2 fun i => ?_⟩
  rw [ToRat.toReal_toRat, ToRat.toReal_toRat]
  exact DynExpr.encloseFloat_mem_of_isInDomain (DynExpr.isRegularCheck_sound (h.1 i)).1
    (Zonotope.interval_contains _ hend) (Interval.mem_point u) 0

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
