module

public import CORALean.Specification.STL.Operations.TreeEliminateTrueFalseWith
public import CORALean.Specification.STL.Definitions.TreeWellFormed

@[expose] public section

/-!
# CORA's `eliminateTrueFalse`, as printed

`@stl/eliminateTrueFalse.m` rewrites `φ U[a,b] true` to `true`. The until is half-open, so
`φ U[a,b] true` needs `φ` on `[0,a)`, and `false U[1,2] true` is false.
`STL.Tree.eliminateTrueFalseCora_until_counterexample` is that;
`STL.Tree.eliminateTrueFalse` keeps the node. CORA also rewrites `true R[a,b] ψ` to `true`, which
is wrong for `a = 0`, where it says `ψ` now; `eliminateTrueFalse` keeps that node too.

# CORA's `eliminateTrueFalse` of `φ U[a,b] true`

`eliminateTrueFalse(until(false, true, [1,2]))` is `true`, though `false U[1,2] true` needs
`false` on `[0,1)` and fails on every trace. See `STL.Tree.eliminateTrueFalseCora`.

## Inputs
* `n` – state dimension
* `ξ` – trace

## Hypotheses
* none

## Conclusion
* CORA's rewriting of until with true changes the meaning of a formula
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       14-October-2026
-- Last update:   30-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


variable {n : ℕ}


-- The model: CORA's code as printed, kept only to be refuted.
/-- `eliminateTrueFalse(obj)` with its rewrite of `φ U[a,b] true` as printed. -/
def STL.Tree.eliminateTrueFalseCora (φ : STL.Tree NNReal ℝ n) : STL.Tree NNReal ℝ n :=
  STL.Tree.eliminateTrueFalseWith (fun _ _ _ => .tt) φ

end CORALean

namespace CORALean

open scoped NNReal


-- =======================================  MAIN THEOREM  ======================================= --

theorem STL.Tree.eliminateTrueFalseCora_until_counterexample (n : ℕ) (ξ : ℝ≥0 → Fin n → ℝ) :
    ∃ φ : STL.Tree NNReal ℝ n,
      φ.IsWellFormed ∧ ¬ (φ.eliminateTrueFalseCora.Satisfies ξ ↔ φ.Satisfies ξ) :=
        by
  refine ⟨.until 1 2 .ff .tt, ⟨one_le_two, trivial, trivial⟩, fun h => ?_⟩
  obtain ⟨t, h₁, -, -, h₄⟩ := h.1 (by simp [STL.Tree.eliminateTrueFalseCora,
    STL.Tree.eliminateTrueFalseWith, STL.Tree.Satisfies])
  exact h₄ 0 (zero_lt_one.trans_le h₁)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
