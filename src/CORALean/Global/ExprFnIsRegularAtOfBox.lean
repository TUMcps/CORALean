module

public import CORALean.Global.ExprFnIsRegularAt
public import Mathlib.Order.Basic

@[expose] public section

/-!
# The domain check of one function's argument

CORA.cpp's `aux_regular` for the elementary functions: the range `[l, h]` of the argument lies in
the open domain, so the function is differentiable at every argument in it.

## Inputs
* `f` – the function
* `l` – lower end of the range
* `h` – upper end of the range
* `x` – argument in the range

## Hypotheses
* `hl` – `x` is at least `l`
* `hh` – `x` is at most `h`
* `hf` – the range lies in the open domain

## Conclusion
* the function is differentiable at `x`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

theorem ExprFn.isRegularAt_of_box {f : ExprFn} {l h x : ℝ} (hl : l ≤ x) (hh : x ≤ h)
    (hf : match f with
      | .log => 0 < l
      | .asin | .acos | .atanh => -1 < l ∧ h < 1
      | .acosh => 1 < l
      | .tan => ∀ t, l ≤ t → t ≤ h → Real.cos t ≠ 0
      | _ => True) : -- --- CONCL ---
    f.IsRegularAt x := by -- --- PROOF ---
  cases f <;> simp only [IsRegularAt] at hf ⊢
  · exact hf x hl hh
  · exact (hf.trans_le hl).ne'
  · exact ⟨(hf.1.trans_le hl).ne', (hh.trans_lt hf.2).ne⟩
  · exact ⟨(hf.1.trans_le hl).ne', (hh.trans_lt hf.2).ne⟩
  · exact hf.trans_le hl
  · exact ⟨hf.1.trans_le hl, hh.trans_lt hf.2⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
