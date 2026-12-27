module

public import CORALean.ContDynamics.LinearSys.Operations.SimulateOde45Float

@[expose] public section

/-!
# The simulation starts at the initial state and has a state for every time

No accuracy is claimed of `LinearSys.simulateOde45Float`: its points are a suggestion.

## Inputs
* `A` – float system matrix, a row each
* `x₀` – float initial state
* `tFinal` – horizon

## Hypotheses
* none

## Conclusion
* the points returned start with `x₀` at time 0, and there are as many states as times
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The points so far start at the initial state. -/
private def LinearSys.aux_Starts (x₀ : Array 𝕋) (r : Array 𝕋 × Array (Array 𝕋)) : Prop :=
  r.1[0]? = some zero ∧ r.2[0]? = some x₀ ∧ r.1.size = r.2.size

omit [FloatOps 𝕋] in
/-- Points appended to a trajectory, as many times as states, keep its start. -/
private theorem LinearSys.aux_append {o : 𝕋} {x₀ : Array 𝕋} {ts X : Array 𝕋}
    {xs Y : Array (Array 𝕋)} (hXY : X.size = Y.size) (t : 𝕋) (x : Array 𝕋)
    (h : ts[0]? = some o ∧ xs[0]? = some x₀ ∧ ts.size = xs.size) : -- --- CONCL ---
    ((ts ++ X).push t)[0]? = some o ∧ ((xs ++ Y).push x)[0]? = some x₀ ∧
      ((ts ++ X).push t).size = ((xs ++ Y).push x).size := by -- --- PROOF ---
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨p1, -⟩ := Array.getElem?_eq_some_iff.mp h1
  obtain ⟨p2, -⟩ := Array.getElem?_eq_some_iff.mp h2
  simp only [Array.getElem?_push, Array.getElem?_append, Array.size_append, Array.size_push]
  refine ⟨?_, ?_, by omega⟩
  · rw [if_neg (by omega), if_pos p1, h1]
  · rw [if_neg (by omega), if_pos p2, h2]

/-- A trial keeps the start. -/
private theorem LinearSys.aux_trial (P : LinearSys.step_OdeSetup 𝕋) (S : LinearSys.step_OdeState 𝕋)
    (x₀ : Array 𝕋) (hd : P.dense.size = 3)
    (h : LinearSys.aux_Starts x₀ (S.times, S.states)) : -- --- CONCL ---
    LinearSys.aux_Starts x₀ ((LinearSys.step_odeTrial P S).times,
      (LinearSys.step_odeTrial P S).states) := by -- --- PROOF ---
  unfold LinearSys.step_odeTrial
  extract_lets
  split
  extract_lets
  split
  · exact h
  · exact LinearSys.aux_append (by simp [hd]) _ _ h

/-- The trials keep the start. -/
private theorem LinearSys.aux_loop (P : LinearSys.step_OdeSetup 𝕋) (x₀ : Array 𝕋)
    (hd : P.dense.size = 3) : -- --- CONCL ---
    ∀ (trials : ℕ) (S : LinearSys.step_OdeState 𝕋), LinearSys.aux_Starts x₀ (S.times, S.states) →
      ∀ r ∈ LinearSys.step_odeLoop P trials S, LinearSys.aux_Starts x₀ r := by -- --- PROOF ---
  intro trials
  induction trials with
  | zero =>
    intro S h r hr
    simp only [LinearSys.step_odeLoop, Option.mem_def] at hr
    split_ifs at hr
    cases hr
    exact h
  | succ trials ih =>
    intro S h r hr
    simp only [LinearSys.step_odeLoop, Option.mem_def] at hr
    split_ifs at hr
    · exact ih _ (LinearSys.aux_trial P S x₀ hd h) r hr
    · cases hr
      exact h


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.simulateOde45Float_start (A : Array (Array 𝕋)) (x₀ : Array 𝕋) (tFinal : 𝕋) :
    ∀ r ∈ LinearSys.simulateOde45Float A x₀ tFinal,
      r.1[0]? = some zero ∧ r.2[0]? = some x₀ ∧ r.1.size = r.2.size :=
  fun r hr => LinearSys.aux_loop _ x₀ (by simp [LinearSys.step_odeDense]) _ _ ⟨rfl, rfl, rfl⟩ r hr

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
