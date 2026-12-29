module

public import CORALean.DiscrDynamics.Road.Operations.Rot2dFloat
public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# `rot2d` turns a point by the angle

At `ℝ` with the real cosine and sine `Road.rot2dFloat` keeps the length of the point, and the inner
and cross product with the point are those of a turn by `θ`.

## Inputs
* `θ` – angle
* `x` – first coordinate
* `y` – second coordinate

## Hypotheses
* none

## Conclusion
* length kept, turned by `θ`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps


-- =======================================  MAIN THEOREM  ======================================= --

theorem Road.rot2dFloat_rotates (θ x y : ℝ) : -- --- CONCL ---
    let q := Road.rot2dFloat Real.cos Real.sin θ x y
    q.1 ^ 2 + q.2 ^ 2 = x ^ 2 + y ^ 2 ∧
      x * q.1 + y * q.2 = Real.cos θ * (x ^ 2 + y ^ 2) ∧
      x * q.2 - y * q.1 = Real.sin θ * (x ^ 2 + y ^ 2) := by -- --- PROOF ---
  intro q
  -- the two coordinates at the reals
  have h1 : q.1 = Real.cos θ * x + -Real.sin θ * y := rfl
  have h2 : q.2 = Real.sin θ * x + Real.cos θ * y := rfl
  rw [h1, h2]
  refine ⟨?_, by ring, by ring⟩
  linear_combination (x ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq θ

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
