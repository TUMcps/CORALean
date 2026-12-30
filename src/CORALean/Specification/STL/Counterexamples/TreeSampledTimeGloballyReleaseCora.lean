module

public import CORALean.Specification.STL.Definitions.Tree

@[expose] public section

/-!
# CORA's rule of sampled time for `globally` over a `release`

`@stl/sampledTime.m` rewrites `G[0, 1](p₁ R[0, b] p₂)` to
`(G[0, 1] p₂ & G[0, 1] p₁) | X (p₂ & (p₁ | (G[0, 1] p₂ & G[0, 1](p₁ R[0, b-1] p₂))))`. The second
disjunct says nothing about the first step, where `p₂` must hold now: the rule of
[1, Table 1] reads `G[0, 1] p₂ & (G[0, 1] p₁ | X (…))`, which `STL.Tree.sampledTimeFloat` takes.

## Inputs
* none

## Hypotheses
* none

## Conclusion
* at `b = 1` there are a formula and a trace that satisfies CORA's result and not the formula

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

/-- `x < 0`, which the trace never satisfies. -/
private def STL.Tree.aux_neg : STL.Tree ℝ≥0 ℝ 1 := .cmp .lt (.var 0) (.num 0)

/-- `x > 0`, which the trace satisfies from the time `1` on. -/
private def STL.Tree.aux_pos : STL.Tree ℝ≥0 ℝ 1 := .cmp .gt (.var 0) (.num 0)


-- =======================================  MAIN THEOREM  ======================================= --

theorem STL.Tree.sampledTimeCora_globally_release_counterexample : -- --- CONCL ---
    ∃ (p₁ p₂ : STL.Tree ℝ≥0 ℝ 1) (ξ : ℝ≥0 → Fin 1 → ℝ),
      (STL.Tree.or (.and (.globally 0 1 p₂) (.globally 0 1 p₁)) (.next 1 (.and p₂ (.or p₁
        (.and (.globally 0 1 p₂) (.globally 0 1 (.release 0 0 p₁ p₂))))))).Satisfies ξ ∧
      ¬ (STL.Tree.globally 0 1 (.release 0 1 p₁ p₂)).Satisfies ξ := by -- --- PROOF ---
  refine ⟨STL.Tree.aux_neg, STL.Tree.aux_pos, fun t _ => if t < 1 then 0 else 1, ?_, ?_⟩
  -- the second disjunct: from the time `1` on the trace is positive
  · have hpos : ∀ s : ℝ≥0, 1 ≤ s → STL.Tree.aux_pos.Satisfies
        (Time.shift (fun t _ => if t < 1 then 0 else 1) s) := by
      intro s hs
      have : ¬ s < 1 := not_lt.2 hs
      simp [STL.Tree.aux_pos, STL.Tree.Satisfies, STL.Cmp.Relates, STL.Expr.eval, Time.shift,
        this]
    have hshift : ∀ (ξ : ℝ≥0 → Fin 1 → ℝ) (a b : ℝ≥0),
        Time.shift (Time.shift ξ a) b = Time.shift ξ (b + a) := by
      intro ξ a b
      funext t
      simp [Time.shift, add_assoc]
    refine Or.inr ⟨hpos 1 le_rfl, Or.inr ⟨?_, ?_⟩⟩
    · rintro ⟨t, -, -, h, -⟩
      rw [hshift] at h
      exact h (hpos _ le_add_self)
    · rintro ⟨t, -, -, h, -⟩
      refine h ?_
      rintro ⟨t', -, ht', h', -⟩
      rw [hshift, hshift] at h'
      exact h' (hpos _ (le_add_self.trans (by rw [add_assoc])))
  -- at the time `0` the formula asks `x > 0`
  · intro h
    refine h ⟨0, le_rfl, zero_le, fun hr => ?_, fun _ _ => trivial⟩
    refine hr ⟨0, le_rfl, zero_le, ?_, fun t ht => absurd ht not_lt_zero⟩
    simp [STL.Tree.aux_pos, STL.Tree.Satisfies, STL.Cmp.Relates, STL.Expr.eval, Time.shift]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
