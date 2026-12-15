module

public import CORALean.ContSet.Taylm.Float.Operations.Basic
public import CORALean.ContSet.Taylm.Float.Theorems.PlusMergedOuter

@[expose] public section

/-!
# `Taylm.sumMerged` encloses the sum

## Inputs
* none

## Hypotheses
* none

## Conclusion
* the sum model encloses the sum of the functions
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.sumMerged_outer : -- --- CONCL ---
    ∀ {m : ℕ} {T : Fin (m + 1) → Taylm 𝕋 n} {f : Fin (m + 1) → Vec ℝ n → ℝ},
    (∀ i, (T i).Encloses (f i)) →
    (Taylm.sumMerged T).Encloses fun t => ∑ i, f i t := by -- --- PROOF ---
  intro m
  induction m with
  | zero => intro T f h; simpa [Taylm.sumMerged] using h 0
  | succ m ih =>
    intro T f h
    have := Taylm.plusMerged_outer (ih (T := fun i => T i.castSucc) (f := fun i => f i.castSucc)
      fun i => h i.castSucc) (h (Fin.last _))
    simpa only [Taylm.sumMerged, Fin.sum_univ_castSucc] using this

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
