module

public import CORALean.ContSet.LevelSet.Float.Operations.SplitEquality

@[expose] public section

/-!
# Splitting a level set is exact

A point meets all constraints exactly if it meets the equalities and the inequalities.

## Inputs
* `n` – number of coordinates
* `L` – a level set of expressions

## Hypotheses
* none

## Conclusion
* the set is the intersection of its two parts
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem ExprLevelSet.splitEquality_exact (n : ℕ) (L : ExprLevelSet 𝕋) : -- --- CONCL ---
    L.toSet n = L.splitEquality.1.toSet n ∩ L.splitEquality.2.toSet n := by -- --- PROOF ---
  ext x
  simp only [toSet, splitEquality, Set.mem_inter_iff, Set.mem_setOf_eq, List.mem_filter,
      decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · exact fun h => ⟨fun c hc => h c hc.1, fun c hc => h c hc.1⟩
  · intro h c hc
    by_cases he : c.2 = .eq
    · exact h.1 c ⟨hc, he⟩
    · exact h.2 c ⟨hc, he⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
