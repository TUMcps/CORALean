module

public import CORALean.Global.Float.SumTree
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# A value computed for the sum of all terms, in some order

`IsComputedSum` says that a number comes out of adding every term of a finite family once, in any
order (`SumTree`), where every operation rounds with a relative error `u` and an absolute error `η`.

## Inputs
* `ι` – names of the terms
* `u` – relative error of an operation
* `η` – absolute error of an operation
* `x` – terms
* `v` – computed value

## Output
* whether `v` is a computed sum of the terms
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `v` is computed in some order of summation that adds every term once. -/
def IsComputedSum {ι : Type} [Fintype ι] (u η : ℝ) (x : ι → ℝ) (v : ℝ) : Prop :=
  ∃ s : SumTree ι, s.leaves.Perm Finset.univ.toList ∧ s.IsComputed u η x v

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
