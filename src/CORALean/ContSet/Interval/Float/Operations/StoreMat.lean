module

public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat

@[expose] public section

/-!
# A matrix with its entries computed once

A matrix is a function of its indices, so a matrix built from others is built again for every entry
that is read. The wrapper holds the entries; `Interval.storeMat_inf` gives the matrix back.

## Inputs
* `M` – the matrix

## Output
* the interval of `M` alone, its entries stored: `.inf` is `M`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} {m n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Interval.storeMat (M : Mat 𝕋 m n) : Interval (Mat 𝕋 m n) := Interval.materialiseMat ⟨M, M⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
