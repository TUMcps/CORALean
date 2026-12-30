module

public import CORALean.Specification.STL.Definitions.Tree
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

/-!
# CORA's rules of sampled time for a `release` that starts one step later

`@stl/sampledTime.m` rewrites `p₁ R[1, b] p₂` to
`p₁ | F[0, 1] p₁ | X (p₁ R[0, b-1] p₂)`, [1, Table 1] with its open window `(0, 1)` written as the
closed `[0, 1]`. A closed window holds the time `1`, where `p₁` is too late: the release asks
`p₂` at the time `1` or `p₁` strictly before. `STL.Tree.sampledTimeFloat` leaves the disjunct out
for a window that starts one step later; the rules for a `finally` and a `globally` over such a
`release` leave out the same look at the time `1`.

## Inputs
* none

## Hypotheses
* none

## Conclusion
* at `b = 2` there are a formula and a continuous trace that satisfies CORA's result and not the
  formula

## References

* [1] [H. Roehm, J. Oehlerking, T. Heinz and M. Althoff. "STL Model Checking of Continuous and
      Hybrid Systems". Proceedings of the International Symposium on Automated Technology for
      Verification and Analysis,
      2016.](../../../../../references/2016/roehm-atva-stl-model-checking.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open scoped NNReal


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `x ≥ 1`, which the trace satisfies from the time `1` on. -/
private def STL.Tree.aux_late : STL.Tree ℝ≥0 ℝ 1 := .cmp .ge (.var 0) (.num 1)

/-- `x > 10`, which the trace does not satisfy up to the time `10`. -/
private def STL.Tree.aux_far : STL.Tree ℝ≥0 ℝ 1 := .cmp .gt (.var 0) (.num 10)


-- =======================================  MAIN THEOREM  ======================================= --

theorem STL.Tree.sampledTimeCora_release_counterexample : -- --- CONCL ---
    ∃ (p₁ p₂ : STL.Tree ℝ≥0 ℝ 1) (ξ : ℝ≥0 → Fin 1 → ℝ), Continuous ξ ∧
      (STL.Tree.or (.or p₁ (.finally 0 1 p₁))
        (.next 1 (.release 0 1 p₁ p₂))).Satisfies ξ ∧
      ¬ (STL.Tree.release 1 2 p₁ p₂).Satisfies ξ := by -- --- PROOF ---
  refine ⟨STL.Tree.aux_late, STL.Tree.aux_far, fun t _ => (t : ℝ), by fun_prop, ?_, ?_⟩
  -- `finally`: at the time `1` the trace is at `1`
  · refine Or.inl (Or.inr ⟨1, zero_le, le_rfl, ?_, fun _ _ => trivial⟩)
    simp [STL.Tree.aux_late, STL.Tree.Satisfies, STL.Cmp.Relates, STL.Expr.eval, Time.shift]
  -- at the time `1`: not `x > 10`, and `x ≥ 1` at no time before
  · intro h
    refine h ⟨1, le_rfl, one_le_two, ?_, fun t ht => ?_⟩
    · norm_num [STL.Tree.aux_far, STL.Tree.Satisfies, STL.Cmp.Relates, STL.Expr.eval,
        Time.shift]
    · simpa [STL.Tree.aux_late, STL.Tree.Satisfies, STL.Cmp.Relates, STL.Expr.eval, Time.shift]
        using ht

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
