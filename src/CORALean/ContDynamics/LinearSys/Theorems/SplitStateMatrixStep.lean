module

public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpAugmented
public import CORALean.ContDynamics.LinearSys.Operations.SplitStateMatrix
public import CORALean.ContDynamics.LinearSys.Theorems.ExpIntegralMulVec

@[expose] public section

/-!
# The sampled system hits the continuous solution at the sample times

The terms that `splitStateMatrix` reads off the first rows of the exponential of `[A M; 0 0] Δt`
advance any state `x` by one step exactly as `x' = Ax + Mu` does with the input `u` held: inputs
that are constant between the sample times give the same states at them, over the reals. The columns
of `M` are those of `B`, of the offset `c` and of the disturbance matrix `E`.

## Inputs
* `A` – system matrix
* `M` – the matrix of the held terms
* `Δt` – time step
* `S` – the first rows of the exponential of the augmented matrix

## Hypotheses
* `hΔt` – time step non-negative
* `hS` – `S` holds those rows

## Conclusion
* one step of the sampled system is the continuous solution after `Δt`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Real Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n q : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- One step of the sampled system is the continuous solution after `Δt`, the terms held. -/
theorem LinearSys.splitStateMatrix_step (A : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin q) ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt) (S : Mat ℝ n (n + q))
    (hS : ∀ i j, S i j = exp (Δt • fromBlocks A M (0 : Matrix (Fin q) (Fin n) ℝ) 0)
      (Sum.inl i) (finSumFinEquiv.symm j)) : -- --- CONCL ---
    ∀ (x : Vec ℝ n) (u : Vec ℝ q),
      Matrix.mulVec (LinearSys.splitStateMatrix S).1 x
          + Matrix.mulVec (LinearSys.splitStateMatrix S).2 u
        = exp (Δt • A) *ᵥ x + ∫ σ in (0 : ℝ)..Δt, exp (σ • A) *ᵥ (M *ᵥ u) := by -- --- PROOF ---
  intro x u
  -- the two blocks of the rows
  have h1 : (LinearSys.splitStateMatrix S).1 = (exp (Δt • A) : Matrix (Fin n) (Fin n) ℝ) := by
    funext i j
    simp [LinearSys.splitStateMatrix, hS, Real.MatExp.exp_augmented]
  have h2 : (LinearSys.splitStateMatrix S).2
      = (Real.MatExp.expIntegral A Δt * M : Matrix (Fin n) (Fin q) ℝ) := by
    funext i j
    simp [LinearSys.splitStateMatrix, hS, Real.MatExp.exp_augmented]
  rw [h1, h2, ← mulVec_mulVec, Real.MatExp.expIntegral_mulVec A (M *ᵥ u) hΔt]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
