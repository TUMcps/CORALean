module

public import CORALean.ContSet.Taylm.Float.Operations.ProdMerged
public import CORALean.ContSet.Taylm.Float.Theorems.TimesMergedOuter

@[expose] public section

/-!
# `Taylm.prodMerged` encloses the product

## Inputs
* none

## Hypotheses
* none

## Conclusion
* the product model encloses the product of the functions
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.prodMerged_outer : -- --- CONCL ---
    ∀ {m : ℕ} {T : Fin (m + 1) → Taylm 𝕋 n} {f : Fin (m + 1) → Vec ℝ n → ℝ},
    (∀ i, (T i).Encloses (f i)) →
    (Taylm.prodMerged T).Encloses fun t => ∏ i, f i t := by -- --- PROOF ---
  intro m
  induction m with
  | zero => intro T f h; simpa [Taylm.prodMerged] using h 0
  | succ m ih =>
    intro T f h
    have := Taylm.timesMerged_outer (Taylm.prodMerged fun i => T i.castSucc).maxOrder
      (ih (T := fun i => T i.castSucc) (f := fun i => f i.castSucc) fun i => h i.castSucc)
      (h (Fin.last _))
    simpa only [Taylm.prodMerged, Fin.prod_univ_castSucc] using this

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
