module

public import CORALean.ContSet.Taylm.Float.Operations.TimesMerged

@[expose] public section

/-!
# `Taylm.prodMerged`

The product of at least one Taylor model as CORA.cpp's `Taylm::prod` multiplies them: from the
first to the last, each product `Taylm.timesMerged` at the order of the running product, which is
the first model's.

## Inputs
* none

## Output
* Taylor model of the product
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Taylm.prodMerged : {m : ℕ} → (Fin (m + 1) → Taylm 𝕋 n) → Taylm 𝕋 n
  | 0, T => T 0
  | _ + 1, T =>
    let P := Taylm.prodMerged fun i => T i.castSucc
    Taylm.timesMerged P.maxOrder P (T (Fin.last _))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
