module

public import CORALean.Global.LinProg.Certify.Operations.MemberCertified
public import CORALean.Global.LinProg.Certify.Theorems.FactorCheckIff

@[expose] public section

/-!
# A point proved in a constrained zonotope is

Up to `reach`: the set has a point that differs from `p` by at most `reach` in every coordinate. At
`reach` zero that point is `p`.

## Inputs
* `S` – the set
* `reach` – how far the point may lie from the set
* `p` – the point
* `x` – the factors of the solver

## Hypotheses
* `h` – the answer is `true`

## Conclusion
* a point of the set within `reach` of `p`
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

theorem ExactConZonotope.memberCertified_sound {S : ExactConZonotope} {reach p x : Array ℚ}
    (h : S.memberCertified reach p x = true) : -- --- CONCL ---
    ∃ q ∈ S.toSet, ∀ i, |q i - (p.getD i 0 : ℚ)| ≤ (reach.getD i 0 : ℚ) := by -- --- PROOF ---
  simp only [memberCertified, List.any_eq_true] at h
  obtain ⟨rows, -, noise, -, h⟩ := h
  generalize repairFactors rows.1 rows.2 noise x = y at h
  simp only [step_near, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  -- the point of the candidate that passed
  refine ⟨_, ⟨_, (S.isFactorQ_iff y).mp h.1, rfl⟩, fun i => ?_⟩
  have := h.2 i
  rw [← Rat.cast_le (K := ℝ), Rat.cast_abs] at this
  simpa [point] using this

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
