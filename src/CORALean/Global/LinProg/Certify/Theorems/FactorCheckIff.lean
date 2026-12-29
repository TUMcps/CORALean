module

public import CORALean.Global.LinProg.Certify.Operations.FactorCheck
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-!
# The exact check of factors is right

## Inputs
* `S` – the set
* `x` – the numbers

## Hypotheses
* none

## Conclusion
* the check passes iff the numbers are factors of the set
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

theorem ExactConZonotope.isFactorQ_iff (S : ExactConZonotope) (x : Array ℚ) : -- --- CONCL ---
    S.isFactorQ x = true ↔ S.IsFactor fun j => ((x.getD j 0 : ℚ) : ℝ) := by -- --- PROOF ---
  simp only [isFactorQ, IsFactor, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, List.mem_range, decide_eq_true_eq]
  -- each condition is the same over ℚ and over ℝ
  refine and_congr (forall_congr' fun j => ?_) (forall₂_congr fun k _ => ?_)
  · rw [← Rat.cast_abs]
    exact_mod_cast Iff.rfl
  · rw [← Rat.cast_inj (α := ℝ)]
    push_cast
    exact Iff.rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
