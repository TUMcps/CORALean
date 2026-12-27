module

public import CORALean.ContDynamics.NonlinearSysDT.Operations.ReachPolyFloat
public import CORALean.ContDynamics.NonlinearSysDT.Theorems.LinReachPolyFloatOuter

@[expose] public section

/-!
# The float reachable sets of a nonlinear discrete-time system hold every run

By induction over the steps: the state after a step lies in its result
(`linReachPolyFloat_outer`), from which the next step starts.

## Inputs
* `fm` – float model with third derivatives
* `sys` – the system
* `κ` – tensor order
* `oe` – order the deviations are reduced to for the quadratic map
* `ρ` – order of the reachable sets
* `order` – the order of equal exponent columns (CORA's hash order)
* `U` – the inputs at each time point
* `N` – number of steps
* `k` – the time point of the states
* `R` – the states
* `L` – the results
* `x` – a run of states
* `u` – its inputs

## Hypotheses
* `h` – the model encloses the system
* `hL` – every step succeeded
* `hx` – the run starts in the states
* `hu` – its inputs lie in their sets
* `hs` – the run follows the system

## Conclusion
* the state after step `i` lies in the result of step `i`
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSysDT.reachPolyFloat_outer {fm : NonlinearSys.FloatThirdModel 𝕋 n m}
    {sys : NonlinearSys n m} (h : fm.Encloses sys) {κ oe ρ : ℕ}
    {order : ℕ → Array (Array ℕ) → Array ℕ}
    {U : ℕ → Zonotope (Vec 𝕋 m)} {N k : ℕ} {R : PolyZonotope (Vec 𝕋 n)}
    {L : List ((PolyZonotope (Vec 𝕋 n) × List ℕ) × Zonotope (Vec 𝕋 n))}
    (hL : L ∈ NonlinearSysDT.reachPolyFloat fm κ oe ρ order U N k R) {x : ℕ → Vec ℝ n}
    {u : ℕ → Vec ℝ m}
    (hx : x k ∈ R.toSet) (hu : ∀ i < N, u (k + i) ∈ (U (k + i)).toSet)
    (hs : ∀ i < N, x (k + i + 1) = sys.f (x (k + i)) (u (k + i))) : -- --- CONCL ---
    ∀ i < N, ∃ S ∈ L[i]?, x (k + i + 1) ∈ S.1.1.toSet := by -- --- PROOF ---
  induction N generalizing k R L with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ N ih =>
    simp only [NonlinearSysDT.reachPolyFloat, Option.pure_def, Option.bind_eq_bind, Option.mem_def,
      Option.bind_eq_some_iff, Option.some.injEq] at hL
    obtain ⟨S, hS, Rs, hRs, rfl⟩ := hL
    -- the first step, then the rest from its result
    have h1 : x (k + 1) ∈ S.1.1.toSet := by
      have e := hs 0 (Nat.succ_pos N)
      rw [Nat.add_zero] at e
      rw [e]
      exact NonlinearSysDT.linReachPolyFloat_outer h hS hx (hu 0 (Nat.succ_pos N))
    intro i hi
    cases i with
    | zero => exact ⟨S, rfl, h1⟩
    | succ i =>
      have hadd : ∀ j, k + 1 + j = k + (j + 1) := fun j => by omega
      have := ih hRs h1 (fun j hj => by rw [hadd]; exact hu _ (Nat.succ_lt_succ hj))
        (fun j hj => by rw [hadd]; exact hs _ (Nat.succ_lt_succ hj)) i (Nat.lt_of_succ_lt_succ hi)
      rwa [hadd] at this

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
