module

public import CORALean.Specification.FourValued.Theorems.Basic
public import CORALean.Specification.FourValuedSignal.Theorems.AtNot
public import CORALean.Specification.FourValuedSignal.Theorems.Basic
public import CORALean.Specification.FourValuedSignal.Theorems.UntilHalfOpenSpec

@[expose] public section

/-!
# The release as the dual of the half-open until

The analyzer reads `phi R psi` as `~(~phi U ~psi)`, as [1, Sec. 4.3 (operators)]. The negation
exchanges the two refinements, so the release is `True` exactly if at every `t' ∈ t + U` `rhs` is
`True` or `lhs` is `True` somewhere on `[t, t')`, and `False` exactly if some `t'` has `rhs` `False`
and `lhs` `False` on `[t, t')`.

## Inputs
* `lhs` – left signal
* `rhs` – right signal
* `U` – time interval

## Hypotheses
* `hl` – the left signal is valid
* `hr` – the right signal is valid

## Conclusion
* the negated until of the negations has these values

## References

* [1] [F. Lercher and M. Althoff. "Using Four-Valued Signal Temporal Logic for Incremental
      Verification of Hybrid Systems". Computer Aided Verification,
      2024.](../../../../../references/2024/lercher-cav-four-valued-stl.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

theorem FourValuedSignal.releaseHalfOpen_spec (lhs rhs : FourValuedSignal ℝ) (hl : lhs.IsValid)
    (hr : rhs.IsValid) (U : STLInterval ℝ) : -- --- CONCL ---
    ∃ u, lhs.not.untilHalfOpen U rhs.not = some u ∧ ∀ t : ℝ, 0 ≤ t →
      (u.not.at t = FourValued.tt ↔ ∀ t', t' - t ∈ U.set → rhs.at t' = FourValued.tt ∨
        ∃ x, t ≤ x ∧ x < t' ∧ lhs.at x = FourValued.tt) ∧
      (u.not.at t = FourValued.ff ↔ ∃ t', t' - t ∈ U.set ∧ rhs.at t' = FourValued.ff ∧
        ∀ x, t ≤ x → x < t' → lhs.at x = FourValued.ff) := by -- --- PROOF ---
  obtain ⟨u, hu, huv, h⟩ := FourValuedSignal.untilHalfOpen_spec lhs.not rhs.not
    (FourValuedSignal.not_isValid _ hl) (FourValuedSignal.not_isValid _ hr) U
  refine ⟨u, hu, fun t ht => ?_⟩
  obtain ⟨-, -, -, htt, hff⟩ := h t ht
  have htn : ∀ v : FourValued, (v.not = .tt ↔ v = .ff) ∧ (v.not = .ff ↔ v = .tt) := by
    intro v; cases v <;> simp [FourValued.not]
  rw [FourValuedSignal.at_not _ huv, (htn _).1, (htn _).2, hff, htt]
  simp only [FourValuedSignal.at_not _ hl, FourValuedSignal.at_not _ hr, (htn _).1, (htn _).2,
    and_self]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
