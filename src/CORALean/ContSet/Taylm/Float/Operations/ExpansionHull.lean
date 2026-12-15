module

public import CORALean.ContSet.Taylm.Float.Operations.Basic
public import CORALean.ContSet.Taylm.Float.Operations.BoundsMono

@[expose] public section

/-!
# `Taylm.expansionHull`

Where CORA.cpp's expansion of an elementary function evaluates the function, its
`priv_expansion_hull`: the hull of the constant term `c` of the model and the range of the model
(`Taylm.boundsMono`). The domain checks of `log`, `asin`, `acos`, `tan` and of the divisor of
`rdivide` test it, and the Lagrange remainder of `Taylm.composeLagrange` is taken over it.

## Inputs
* `T` – Taylor model

## Output
* the interval `[min(c, lo), max(c, hi)]`, `[lo, hi]` the range of `T`
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Taylm.expansionHull (T : Taylm 𝕋 n) : Interval 𝕋 :=
  -- 1. the constant term and the bounds of the model
  let c := T.constTerm
  let B := T.boundsMono
  -- 2. their hull
  ⟨minimum c B.inf, maximum c B.sup⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
