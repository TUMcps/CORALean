module

public import CORALean.ContDynamics.NonlinearSys.Operations.SimulateRk4Float
public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# For a linear system a Runge-Kutta step is the exponential series to the fourth order

In exact arithmetic one step of `simulateRk4Float` for `x' = A x` is
`Σ_{i ≤ 4} (h A)^i / i! x`, the solution `e^{hA} x` truncated after its fourth term, and the run is
this step repeated: the state at the `k`-th sampling time is that of `k · substeps` steps. So the
run is exact up to terms of order `h⁵` per step.

## Inputs
* `A` – state matrix
* `h` – size of an integration step
* `substeps` – integration steps per sampling step
* `steps` – sampling steps
* `x` – start state

## Hypotheses
* none

## Conclusion
* the run is the truncated series applied `k · substeps` times at the `k`-th sampling time
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- One step is the truncated series. -/
private theorem aux_step (A : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (x : Vector ℝ n) : -- --- CONCL ---
    NonlinearSys.rk4StepFloat (𝕋 := ℝ) (fun y => some (Vector.ofFn (A *ᵥ fun i => y[i]))) h x
      = some (Vector.ofFn
        (∑ i ∈ Finset.range 5, (h ^ i / i.factorial) • (A ^ i) *ᵥ fun j => x[j]))
      := by -- --- PROOF ---
  -- a state plus a multiple of a slope
  have e : ∀ (k : Fin n → ℝ) (c : ℝ),
      (fun i : Fin n => (Vector.ofFn (fun j : Fin n => x[j] + (Vector.ofFn k)[j] * c))[i])
        = (fun j => x[j]) + c • k := fun k c => by
    funext i
    simp [mul_comm]
  simp only [NonlinearSys.rk4StepFloat, FloatOps.addUp, FloatOps.mulUp, FloatOps.divUp,
    FloatOps.one,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, e]
  -- both sides as combinations of the powers of `A` applied to `x`
  congr 1
  funext i
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_succ', pow_zero,
    Matrix.mul_one, mulVec_add, mulVec_smul, ← mulVec_mulVec, one_mulVec]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, Pi.add_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, Nat.factorial, Nat.cast_one]
  push_cast
  ring

/-- `substeps` steps are the series applied that often. -/
private theorem aux_sample (A : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (substeps : ℕ)
    (x : Vector ℝ n) : -- --- CONCL ---
    (fun o => o.bind (NonlinearSys.rk4StepFloat (𝕋 := ℝ)
        (fun y => some (Vector.ofFn (A *ᵥ fun i => y[i]))) h))^[substeps] (some x)
      = some ((fun y : Vector ℝ n => Vector.ofFn
        (∑ i ∈ Finset.range 5, (h ^ i / i.factorial) • (A ^ i) *ᵥ fun j => y[j]))^[substeps] x)
      := by -- --- PROOF ---
  induction substeps with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Option.bind_some, aux_step]


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.simulateRk4Float_linear (A : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (substeps steps : ℕ) (x : Vector ℝ n) : -- --- CONCL ---
    NonlinearSys.simulateRk4Float (𝕋 := ℝ) (fun y => some (Vector.ofFn (A *ᵥ fun i => y[i]))) h
        substeps steps x
      = some ((List.range (steps + 1)).map fun k => (fun y : Vector ℝ n => Vector.ofFn
        (∑ i ∈ Finset.range 5, (h ^ i / i.factorial) • (A ^ i) *ᵥ fun j => y[j]))^[k * substeps] x)
      := by -- --- PROOF ---
  -- sampling step by sampling step
  induction steps generalizing x with
  | zero => simp [NonlinearSys.simulateRk4Float]
  | succ m ih =>
    rw [NonlinearSys.simulateRk4Float, aux_sample]
    simp only [Option.bind_eq_bind, Option.bind_some, ih, Option.pure_def, Option.some.injEq]
    -- the start, then every later sampling time one sample further on
    rw [List.range_succ_eq_map (n := m + 1), List.map_cons, List.map_map]
    refine congrArg₂ _ (by simp) (List.map_congr_left fun k _ => ?_)
    rw [Function.comp_apply, ← Function.iterate_add_apply, Nat.succ_eq_add_one]
    congr 2
    ring

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
