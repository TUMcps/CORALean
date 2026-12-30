module

public import CORALean.ContSet.ProbZonotope.Float.Operations.Basic
public import CORALean.ContSet.Ellipsoid.Float.Theorems.CheckGramSound
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Vectors that pass the check reproduce the scaled covariance

## Inputs
* `tol` – tolerance
* `m` – the confidence bound
* `S` – the covariance
* `F` – witness generators or function
* `l` – a direction

## Hypotheses
* `h` – the check passes

## Conclusion
* along every `l`, `Σ (lᵀ f)²` is within `tol · scale · (Σ |l|)²` of `m² lᵀ Σ l`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem ProbZonotope.checkGenerators_sound {tol m : ℚ} {S : Matrix (Fin n) (Fin n) ℚ}
    {F : List (Fin n → ℚ)} (h : ProbZonotope.checkGenerators tol m S F = true)
    (l : Fin n → ℝ) : -- --- CONCL ---
    |(F.map fun f => (l ⬝ᵥ fun i => (f i : ℝ)) ^ 2).sum -
        (m : ℝ) ^ 2 * (l ⬝ᵥ (S.map (Rat.cast : ℚ → ℝ) *ᵥ l))| ≤
      ((tol * (1 + ∑ i, ∑ j, |m ^ 2 * ((S i j + S j i) / 2)|) : ℚ) : ℝ) *
        (∑ i, |l i|) ^ 2 := by -- --- PROOF ---
  have := Ellipsoid.checkGram_sound h l
  have e : l ⬝ᵥ ((Matrix.map (fun i j => m ^ 2 * ((S i j + S j i) / 2)) (Rat.cast : ℚ → ℝ)) *ᵥ l) =
      (m : ℝ) ^ 2 * (l ⬝ᵥ (S.map (Rat.cast : ℚ → ℝ) *ᵥ l)) := by
    set M := S.map (Rat.cast : ℚ → ℝ) with hM
    have e1 : (Matrix.map (fun i j => m ^ 2 * ((S i j + S j i) / 2)) (Rat.cast : ℚ → ℝ)) =
        ((m : ℝ) ^ 2 / 2) • (M + Mᵀ) := by
      ext i j
      simp [hM]
      ring
    have e2 : l ⬝ᵥ (Mᵀ *ᵥ l) = l ⬝ᵥ (M *ᵥ l) := by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    rw [e1, smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add, e2, smul_eq_mul]
    ring
  rwa [e] at this

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
