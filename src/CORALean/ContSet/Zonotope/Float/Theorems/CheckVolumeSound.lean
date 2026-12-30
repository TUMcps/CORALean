module

public import CORALean.ContSet.Zonotope.Float.Operations.CheckVolume
public import CORALean.ContSet.Zonotope.Real.Operations.Volume
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A volume that passes the check is the volume of the zonotope

## Inputs
* `k` – number of generators or vectors
* `tol` – tolerance
* `v` – the claimed value or witness
* `G` – the generators
* `c` – the center

## Hypotheses
* `h` – the check passes

## Conclusion
* the volume of the zonotope is `V` with `|v - V| ≤ tol · (V + 1)`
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

theorem Zonotope.checkVolume_sound {k : ℕ} {tol v : ℚ} {G : Fin k → Fin n → ℚ}
    (h : Zonotope.checkVolume tol G v = true) (c : Fin n → ℝ) : -- --- CONCL ---
    ∃ W : ℝ, (⟨k, c, fun j i => (G j i : ℝ)⟩ : Real.Zonotope (Fin n → ℝ)).volume =
      ENNReal.ofReal W ∧ |(v : ℝ) - W| ≤ tol * (W + 1) := by -- --- PROOF ---
  simp only [Zonotope.checkVolume, decide_eq_true_eq] at h
  refine ⟨(Zonotope.step_volume G : ℚ), ?_, by exact_mod_cast h⟩
  unfold Real.Zonotope.volume Zonotope.step_volume
  congr 1
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with hS
  · have e : (Matrix.of fun i k => ((G (S.orderEmbOfFin hS k) i : ℚ) : ℝ)) =
        (Matrix.of fun i k => G (S.orderEmbOfFin hS k) i : Matrix (Fin n) (Fin n) ℚ).map
          (Rat.castHom ℝ) := by
      ext i k
      rfl
    have d := RingHom.map_det (Rat.castHom ℝ)
      (Matrix.of fun i k => G (S.orderEmbOfFin hS k) i : Matrix (Fin n) (Fin n) ℚ)
    rw [RingHom.mapMatrix_apply, ← e] at d
    rw [← d]
    simp
  · simp

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
