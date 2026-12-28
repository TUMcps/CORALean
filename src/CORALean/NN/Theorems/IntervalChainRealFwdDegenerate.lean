module

public import CORALean.NN.Operations.IntervalChainFwd
public import CORALean.NN.Operations.IntervalChainToChain
public import CORALean.NN.Operations.ChainEval

@[expose] public section

/-!
# The real interval forward pass at a point is the evaluation

With equal bounds the radius of every linear layer is zero and an activation applies `σ` to both.

## Inputs
* none

## Hypotheses
* none

## Conclusion
* both bounds of the pass are the evaluation
-/

-- Authors:       Claude Sonnet 5.5, Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix


-- =======================================  MAIN THEOREM  ======================================= --

theorem IntervalChain.real_fwd_degenerate : -- --- CONCL ---
    ∀ {n k : ℕ} (c : Real.IntervalChain n k) (x : Vec ℝ n),
    c.fwd (x, x) = (c.toChain.eval x, c.toChain.eval x) := by -- --- PROOF ---
  intro n k c
  induction c with
  | nil => intro x; rfl
  | linear W b rest ih =>
    intro x
    have hx : (1 / 2 : ℝ) • (x + x) = x := by
      rw [← two_smul ℝ x, smul_smul]; norm_num
    simp only [Real.IntervalChain.fwd, Real.IntervalChain.toChain, Chain.eval, hx, sub_self,
      smul_zero, Matrix.mulVec_zero, sub_zero, add_zero]
    exact ih _
  | act σ σ' rest ih =>
    intro x
    simp only [Real.IntervalChain.fwd, Real.IntervalChain.toChain, Chain.eval]
    exact ih _

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
