module

public import CORALean.ContSet.Taylm.Float.Operations.ElemLagrange

@[expose] public section

/-!
# `Taylm.rdivideLagrange`

The quotient of two Taylor models as CORA.cpp's `Taylm::rdivide` computes it: the model of `1 / S`
(`Taylm.elemLagrange` of `inverse`), then the product of `T` with it at the order of `T`
(`Taylm.timesMerged`); `none` where the hull of the divisor's expansion may hold `0`. Bit for bit
CORA.cpp's at round-to-nearest, and an enclosure at every guaranteed format
(`Taylm.rdivideLagrange_outer`).

## Inputs
* `p` – the first tuning parameter of the interval functions
* `k` – the second tuning parameter of the interval functions
* `T` – dividend
* `S` – divisor

## Output
* Taylor model of the quotient, or `none`
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Taylm.rdivideLagrange (p k : ℕ) (T S : Taylm 𝕋 n) : Option (Taylm 𝕋 n) :=
  -- 1. the series of `1 / S` and its Lagrange remainder
  (Taylm.elemLagrange p k .inverse S).map fun R =>
    -- 2. the product with the model of `1 / S`
    Taylm.timesMerged T.maxOrder T R

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
