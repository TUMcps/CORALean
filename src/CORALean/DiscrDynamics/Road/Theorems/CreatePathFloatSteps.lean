module

public import CORALean.DiscrDynamics.Road.Operations.CreatePathFloat
public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Every segment of a created path has its length

At `ℝ` consecutive states of `Road.createPathFloat` lie `L` apart, along the heading of the earlier
one.

## Inputs
* `L` – length of a segment
* `start` – heading and point
* `turns` – change of the heading per segment

## Hypotheses
* none

## Conclusion
* consecutive points lie `L` apart along the heading
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps


-- =======================================  MAIN THEOREM  ======================================= --

theorem Road.createPathFloat_steps (L : ℝ) (start : ℝ × ℝ × ℝ) (turns : List ℝ) : -- --- CONCL ---
    (Road.createPathFloat Real.cos Real.sin L start turns).IsChain
      (fun s t => t.2.1 = s.2.1 + L * Real.cos s.1 ∧ t.2.2 = s.2.2 + L * Real.sin s.1 ∧
        (t.2.1 - s.2.1) ^ 2 + (t.2.2 - s.2.2) ^ 2 = L ^ 2) := by -- --- PROOF ---
  unfold Road.createPathFloat
  induction turns generalizing start with
  | nil => simp
  | cons δ rest ih =>
    rw [List.scanl_cons]
    refine List.IsChain.cons (ih _) fun t ht => ?_
    -- the second state is one step from the start
    rw [List.head?_scanl, Option.mem_some_iff] at ht
    subst ht
    refine ⟨rfl, rfl, ?_⟩
    change (start.2.1 + L * Real.cos start.1 - start.2.1) ^ 2 +
      (start.2.2 + L * Real.sin start.1 - start.2.2) ^ 2 = L ^ 2
    linear_combination L ^ 2 * Real.sin_sq_add_cos_sq start.1

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
