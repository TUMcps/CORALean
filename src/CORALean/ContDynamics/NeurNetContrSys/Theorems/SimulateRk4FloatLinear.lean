module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.SimulateRk4Float
public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# For a linear plant the held input enters each integration step as the exponential series

In exact arithmetic the inner steps of a control period for `x' = A x + c`, `c` the effect of the
input read at the start of the period, are those of the autonomous method: one integration step is
`x + Σ_{1 ≤ i ≤ 4} hⁱ / i! · Aⁱ⁻¹ (A x + c)`, the solution of the period's linear system truncated
after the fourth term. The controller is arbitrary.

## Inputs
* `A` – state matrix of the plant
* `c` – constant term under the held input
* `ctrl` – controller
* `h` – size of an integration step
* `x` – state

## Hypotheses
* none

## Conclusion
* if the controller has a value at `x`, the run of one period of one step is `x` and the truncated
  series
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float

variable {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- One integration step of the plant under the held input. -/
private theorem aux_step (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (h : ℝ)
    (x : Vector ℝ n) : -- --- CONCL ---
    NonlinearSys.rk4StepFloat (𝕋 := ℝ)
        (fun y => some (Vector.ofFn (A *ᵥ (fun i => y[i]) + c))) h x
      = some (Vector.ofFn ((fun j => x[j]) + ∑ i ∈ Finset.range 4,
        (h ^ (i + 1) / (i + 1).factorial) • (A ^ i) *ᵥ (A *ᵥ (fun j => x[j]) + c)))
      := by -- --- PROOF ---
  -- a state plus a multiple of a slope
  have e : ∀ (k : Fin n → ℝ) (d : ℝ),
      (fun i : Fin n => (Vector.ofFn (fun j : Fin n => x[j] + (Vector.ofFn k)[j] * d))[i])
        = (fun j => x[j]) + d • k := fun k d => by
    funext i
    simp [mul_comm]
  simp only [NonlinearSys.rk4StepFloat, FloatOps.addUp, FloatOps.mulUp, FloatOps.divUp,
    FloatOps.one, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, e]
  congr 1
  funext i
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_succ', pow_zero,
    Matrix.mul_one, mulVec_add, mulVec_smul, ← mulVec_mulVec, one_mulVec]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, Pi.add_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, Nat.factorial]
  push_cast
  ring


/-- One period of one inner step of one integration step, at any scalar. -/
private theorem aux_one {𝕋 : Type} [FloatOps 𝕋] {ctrl : Vector 𝕋 n → Option (Vector 𝕋 m)}
    {f : Vector 𝕋 m → Vector 𝕋 n → Option (Vector 𝕋 n)} {h : 𝕋} {x y : Vector 𝕋 n}
    {u : Vector 𝕋 m} (hu : ctrl x = some u)
    (hy : NonlinearSys.rk4StepFloat (f u) h x = some y) : -- --- CONCL ---
    NeurNetContrSys.simulateRk4Float ctrl f [[(h, 1)]] x = some [x, y] := by -- --- PROOF ---
  simp [NeurNetContrSys.simulateRk4Float, hu, hy]


-- =======================================  MAIN THEOREM  ======================================= --

theorem NeurNetContrSys.simulateRk4Float_linear (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (ctrl : Vector ℝ n → Option (Vector ℝ m)) (h : ℝ) (x : Vector ℝ n) : -- --- CONCL ---
    ∀ _u ∈ ctrl x, NeurNetContrSys.simulateRk4Float (𝕋 := ℝ) ctrl
        (fun _ y => some (Vector.ofFn (A *ᵥ (fun i => y[i]) + c))) [[(h, 1)]] x
      = some [x, Vector.ofFn ((fun j => x[j]) + ∑ i ∈ Finset.range 4,
        (h ^ (i + 1) / (i + 1).factorial) • (A ^ i) *ᵥ (A *ᵥ (fun j => x[j]) + c))]
      := by -- --- PROOF ---
  intro u hu
  exact aux_one hu (aux_step A c h x)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
