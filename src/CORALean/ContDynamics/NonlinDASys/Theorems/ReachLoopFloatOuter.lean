module

public import CORALean.ContDynamics.NonlinDASys.Operations.ReachLoopFloat
public import CORALean.ContDynamics.NonlinDASys.Theorems.IsTrajectoryShift
public import CORALean.ContDynamics.NonlinDASys.Theorems.LinReachLoopFloatOuter
public import CORALean.ContDynamics.NonlinDASys.Theorems.MemAlgSet

@[expose] public section

/-!
# The float reach holds every solution of a differential-algebraic system

By induction over the steps (`linReachLoopFloat_outer`): the end of a step is in its end set with
its relation, and from there on the solution is one from that set. Whatever the points given are,
the sets hold every solution with `y` continuous whose start is in the start set and the relation;
that a solution exists is not claimed.

## Inputs
* `fm` – float model of `(f, g)` over `(x, y)`
* `sys` – differential-algebraic system
* `U` – input zonotope
* `options` – reachability options
* `enlarge` – enlargement of the guesses, CORA's `1.1`
* `floor` – least radius added to the guess of `w`
* `fuel` – iteration bound of both loops
* `points` – points and matrices of the linearizations, one per step
* `R` – start zonotope
* `rel` – relation of the algebraic variables at the start
* `errX` – the last step's bound of the abstraction error
* `errY` – the last step's bound of `w`

## Hypotheses
* `h` – the model encloses the stacked field

## Conclusion
* one step per point, and in window `k` every solution on the horizon is in the set of step `k`,
  its algebraic variables in the algebraic set of that step, and both at the end of the window
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n p m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- Every solution over the horizon from `R` with the relation `rel`, `y` continuous, is in the
sets of the steps, its algebraic variables in the relations of the steps. -/
theorem NonlinDASys.reachLoopFloat_outer
    {fm : NonlinearSys.FloatHessModel 𝕋 (n + p) m} {sys : NonlinDASys n p m}
    (h : fm.Encloses sys.stacked) {U : Zonotope (Vec 𝕋 m)}
    {options : LinearSys.ReachFloatOptions 𝕋} {enlarge floor : 𝕋} {fuel : ℕ}
    {points : List (NonlinDASys.LoopPoint 𝕋 n p)} {R : Zonotope (Vec 𝕋 n)}
    {rel : NonlinDASys.AlgRelation 𝕋 n p} {errX : Vec 𝕋 n} {errY : Vec 𝕋 p} : -- --- CONCL ---
    ∀ Ss ∈ NonlinDASys.reachLoopFloat fm U options enlarge floor fuel points R rel errX errY,
      Ss.length = points.length ∧
      ∀ {x : ℝ → Vec ℝ n} {y : ℝ → Vec ℝ p} {u : ℝ → Vec ℝ m} {z : ℝ → Vec ℝ sys.q},
        sys.IsTrajectory (S := ExactSet) (Set.Icc 0 ((points.length : ℝ) * toReal options.Δt))
          R.toSet U.toSet x y u z →
        ContinuousOn y (Set.Icc 0 ((points.length : ℝ) * toReal options.Δt)) →
        rel.Holds (x 0) (y 0) → ∀ (k : ℕ) (hk : k < Ss.length),
        (∀ t ∈ Set.Icc ((k : ℝ) * toReal options.Δt) (((k : ℝ) + 1) * toReal options.Δt),
          x t ∈ Ss[k].Rti.toSet ∧ y t ∈ (Ss[k].rel.algSet Ss[k].Rti).toSet) ∧
        x (((k : ℝ) + 1) * toReal options.Δt) ∈ Ss[k].Rtp.toSet ∧
          y (((k : ℝ) + 1) * toReal options.Δt) ∈
            (Ss[k].rel.algSet Ss[k].Rtp).toSet := by -- --- PROOF ---
  induction points generalizing R rel errX errY with
  | nil =>
    intro Ss hSs
    simp only [NonlinDASys.reachLoopFloat, Option.mem_def, Option.some.injEq] at hSs
    subst hSs
    exact ⟨rfl, fun _ _ _ k hk => absurd hk (Nat.not_lt_zero k)⟩
  | cons P points ih =>
    -- the first step, and the steps after it from its end
    intro Ss hSs
    simp only [NonlinDASys.reachLoopFloat, Option.bind_eq_bind, Option.mem_def,
      Option.bind_eq_some_iff, Zonotope.materialise_eq] at hSs
    obtain ⟨S, hS, rest, hrest, hpure⟩ := hSs
    simp only [pure, Option.some.injEq] at hpure
    subst hpure
    obtain ⟨hΔt, hout⟩ := NonlinDASys.linReachLoopFloat_outer h _ hS
    obtain ⟨hlen, hrestout⟩ := ih _ hrest
    set Δt := toReal options.Δt
    refine ⟨by simp [hlen], fun {x y u z} traj hy hrel k hk => ?_⟩
    have hN : ((P :: points).length : ℝ) * Δt = Δt + (points.length : ℝ) * Δt := by
      push_cast [List.length_cons]; ring
    rw [hN] at traj hy
    have hnn : 0 ≤ (points.length : ℝ) * Δt := by positivity
    -- the first step, on its own window
    have hsub : Set.Icc 0 Δt ⊆ Set.Icc 0 (Δt + (points.length : ℝ) * Δt) :=
      Set.Icc_subset_Icc_right (by linarith)
    have first := traj.shift (a := 0) (b := Δt) (Z := R.toSet) le_rfl (by linarith) traj.init
    simp only [zero_add] at first
    obtain ⟨hwin, hend⟩ := hout hΔt.le le_rfl first (hy.mono hsub) hrel
    have hend' := Reduce.reduce_outer S.Rtp options.ρ (hend rfl)
    have hrelend := (hwin Δt ⟨hΔt.le, le_rfl⟩).2
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.cast_zero, zero_mul, zero_add, one_mul]
      refine ⟨fun t ht => ?_, hend', hrelend.mem_algSet hend'⟩
      have hx := Reduce.reduce_outer S.Rti options.ρ (hwin t ht).1
      exact ⟨hx, (hwin t ht).2.mem_algSet hx⟩
    | succ k =>
      -- the solution re-anchored at `Δt`, from where the first step left it
      have hy' : ContinuousOn (fun s => y (Δt + s)) (Set.Icc 0 ((points.length : ℝ) * Δt)) :=
        hy.comp ((continuous_const.add continuous_id).continuousOn) fun s hs =>
          ⟨add_nonneg hΔt.le hs.1, add_le_add_right hs.2 Δt⟩
      have key := hrestout (traj.shift (a := Δt) (b := (points.length : ℝ) * Δt)
        (Z := (Reduce.reduce S.Rtp options.ρ).toSet) hΔt.le le_rfl hend') hy'
          (by simpa using hrelend) k (by simpa using hk)
      have he : ∀ r : ℝ, Δt + (r - Δt) = r := fun r => by ring
      have hk' : Δt + ((k : ℝ) + 1) * Δt = (((k + 1 : ℕ) : ℝ) + 1) * Δt := by push_cast; ring
      simp only [List.getElem_cons_succ]
      refine ⟨fun t ht => ?_, hk' ▸ key.2⟩
      have := key.1 (t - Δt) ⟨by push_cast at ht; linarith [ht.1], by
        push_cast at ht; linarith [ht.2]⟩
      simpa only [he] using this

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
