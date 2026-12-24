module

public import CORALean.ContSet.LevelSet.Float.Operations.Complement
public import CORALean.Global.ExprFloatEval

@[expose] public section

/-!
# The complement of a level set is exact

The points of the result are those outside of the set, at every dtype.

## Inputs
* `n` – number of coordinates
* `L` – a level set of expressions

## Hypotheses
* none

## Conclusion
* the result is the complement
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem ExprLevelSet.complement_exact {n : ℕ} {L : ExprLevelSet 𝕋} : -- --- CONCL ---
    ∀ C ∈ L.complement, C.toSet n = (L.toSet n)ᶜ := by -- --- PROOF ---
  intro C hC
  unfold complement at hC
  split at hC
  · rename_i f h
    simp only [Option.mem_def, Option.some.injEq] at hC
    subst hC
    ext x
    simp [toSet, h, Real.CompOp.holds, ExprData.eval_negFloat]
  · rename_i f h
    simp only [Option.mem_def, Option.some.injEq] at hC
    subst hC
    ext x
    simp [toSet, h, Real.CompOp.holds, ExprData.eval_negFloat]
  · simp at hC

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
