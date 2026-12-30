module

public import CORALean.ContSet.Ellipsoid.Float.Operations.InverseExact
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A computed inverse is a right inverse

## Inputs
* `Q` – the matrix

## Hypotheses
* none

## Conclusion
* every `P` that is returned has `Q P = 1`, over ℚ and over ℝ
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

theorem Ellipsoid.inverseExact_sound (Q : Matrix (Fin n) (Fin n) ℚ) : -- --- CONCL ---
    ∀ P ∈ Ellipsoid.inverseExact Q,
      Q * P = 1 ∧ Q.map (Rat.cast : ℚ → ℝ) * P.map (Rat.cast : ℚ → ℝ) = 1 := by -- --- PROOF ---
  intro P (h : Ellipsoid.inverseExact Q = some P)
  simp only [Ellipsoid.inverseExact] at h
  split_ifs at h with hQ
  obtain rfl := Option.some.inj h
  have h1 := Matrix.ext hQ
  refine ⟨h1, ?_⟩
  ext i j
  have e := congrArg (fun r : ℚ => (r : ℝ)) (congrFun (congrFun h1 i) j)
  simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_sum,
    Rat.cast_mul] using e

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
