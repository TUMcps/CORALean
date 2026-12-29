module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprDiffHasDerivAt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# The mean value theorem for an expression tree

## Inputs
* `e` – expression tree
* `x` – state of the first point
* `x'` – state of the second point
* `u` – input of the first point
* `u'` – input of the second point

## Hypotheses
* `he` – regular on the segment

## Conclusion
* the difference of two values is that of the points times the derivatives between them
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.exists_eval_sub_eq {e : DynExpr 𝕋} {x x' : Vec ℝ n} {u u' : Vec ℝ m}
    (he : ∀ s ∈ Set.Icc (0 : ℝ) 1, e.IsRegularAt (x' + s • (x - x')) (u' + s • (u - u')))
    : -- --- CONCL ---
    ∃ c ∈ Set.Icc (0 : ℝ) 1, e.eval x u - e.eval x' u'
      = ∑ v : Fin (n + m), (e.diff n v).eval (x' + c • (x - x')) (u' + c • (u - u'))
        * Fin.append (x - x') (u - u') v := by -- --- PROOF ---
  have hline := fun s hs => DynExpr.hasDerivAt_eval_line (he s hs)
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope
    (fun s => e.eval (x' + s • (x - x')) (u' + s • (u - u')))
    (fun s => ∑ v : Fin (n + m), (e.diff n v).eval (x' + s • (x - x')) (u' + s • (u - u'))
      * Fin.append (x - x') (u - u') v)
    zero_lt_one (fun s hs => (hline s hs).continuousAt.continuousWithinAt)
    (fun s hs => hline s (Set.Ioo_subset_Icc_self hs))
  refine ⟨c, Set.Ioo_subset_Icc_self hc, ?_⟩
  rw [hceq]
  simp

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
