module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.Float.Sqrt

@[expose] public section

/-!
# `Ellipsoid.generatorColumnsCora`

CORA.cpp's `priv_generator_columns` of an ellipsoid's shape matrix in its order, so that a run at
the round-to-nearest scalar is CORA.cpp's bit for bit on its lean backend: from the singular value
decomposition `Q = U diag(s) Uᵀ`, each column `j` of `U` multiplied by `sqrt(s_j)`, one rounding per
entry. The decomposition (CORA.cpp's backend `svd`) is an input, not computed here. It is a
nearest-only definition: no claim that the columns span the ellipsoid.

## Inputs
* `U` – the left singular vectors of the shape matrix
* `s` – its singular values

## Output
* the generator columns `U diag(sqrt(s))`
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.generatorColumnsCora (U : Mat 𝕋 n n) (s : Vec 𝕋 n) : Mat 𝕋 n n :=
  fun i j => mulUp (U i j) (sqrtUp 0 (s j))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
