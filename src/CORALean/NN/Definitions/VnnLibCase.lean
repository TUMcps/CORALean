module

public import CORALean.Global.Float.Instances.Real.Instances
public import CORALean.NN.Definitions.VnnLibProperty

@[expose] public section

/-!
# VNN-LIB: the points of a case

The inputs and outputs that belong to a case: inside its interval, its relations and one of its
polytopes.

## Inputs
* `x` – values of the variables
* `row` – the row

## Output
* the value of the row
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The row at the variables `x`. -/
noncomputable def VnnLib.dot (x : ℕ → ℝ) (row : List (ℕ × ℝ)) : ℝ :=
  (row.map fun t => t.2 * x t.1).sum

/-- The inputs `x` lie in the interval and satisfy the relations. -/
def VnnLib.Case.ContainsInputs (c : VnnLib.Case ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ i v, c.lo[i]? = some (some v) → v ≤ x i) ∧ (∀ i v, c.hi[i]? = some (some v) → x i ≤ v) ∧
    ∀ r ∈ c.relations, VnnLib.dot x r.row + r.constant ≤ 0

/-- The inputs `x` and outputs `y` are of the case. -/
def VnnLib.Case.Contains (c : VnnLib.Case ℝ) (x y : ℕ → ℝ) : Prop :=
  c.ContainsInputs x ∧ ∃ p ∈ c.polytopes, ∀ r ∈ p, VnnLib.dot y r.1 ≤ r.2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
