module

public import CORALean.ContSet.Taylm.Float.Operations.Basic
public import CORALean.ContSet.Taylm.Float.Operations.RangePow
public import CORALean.ContSet.Taylm.Float.Operations.TimesZeroInf

@[expose] public section

/-!
# `Taylm.polyBoundsOn`

The range of a term list over a box in CORA.cpp's order: each term from its coefficient on
multiplied by the ranges of the powers of the variables, first to last, and the terms added first to
last from zero.

## Inputs
* `L` – terms of the polynomial
* `B` – box of the variables

## Output
* enclosure of the polynomial's range over the box
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Taylm.polyBoundsOn (L : List (𝕋 × (Fin n → ℕ))) (B : Fin n → Interval 𝕋) : Interval 𝕋 :=
  Taylm.sumRanges (fun a => (List.finRange n).foldl
    (fun I k => Taylm.timesZeroInf I (Taylm.rangePow (B k) (a.2 k))) ⟨a.1, a.1⟩) ⟨zero, zero⟩ L

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
