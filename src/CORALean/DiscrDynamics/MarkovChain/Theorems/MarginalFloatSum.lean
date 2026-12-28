module

public import CORALean.DiscrDynamics.MarkovChain.Operations.MarginalFloat
public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The marginal of a segment is the sum over its cells

At `ℝ`, `MarkovChain.marginalFloat` is the probability that the state is a cell of the segment: the
sum over the cells of the segment and over the inputs.

## Inputs
* `seg` – segment of every cell along the dimension
* `p` – probabilities of the states and their inputs
* `k` – segment

## Hypotheses
* none

## Conclusion
* the double sum
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {N m S : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MarkovChain.marginalFloat_eq (seg : Fin N → Fin S) (p : Fin (N + 1) → Fin m → ℝ)
    (k : Fin S) : -- --- CONCL ---
    MarkovChain.marginalFloat seg p k
      = ∑ c, if seg c = k then ∑ u, p c.succ u else 0 := by -- --- PROOF ---
  -- the inner fold is the sum over the inputs
  have inner : ∀ c : Fin N,
      (List.finRange m).foldr (fun u acc => addUp (p c.succ u) acc) (zero : ℝ)
        = ∑ u, p c.succ u := fun c => by
    rw [Fin.sum_univ_def, List.sum_eq_foldr, List.foldr_map]
    rfl
  -- the outer fold adds the chosen terms
  have step : (fun (total : ℝ) (c : Fin N) =>
      if seg c = k then
        addUp total ((List.finRange m).foldr (fun u acc => addUp (p c.succ u) acc) zero)
      else total)
      = fun total c => total + if seg c = k then ∑ u, p c.succ u else 0 := by
    funext total c
    rw [inner c]
    split_ifs
    · rfl
    · exact (add_zero total).symm
  unfold MarkovChain.marginalFloat
  rw [step, Fin.sum_univ_def, List.sum_eq_foldl, List.foldl_map]
  rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
