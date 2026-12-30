module

public import CORALean.ContSet.Zonotope.Float.Zonotope
public import CORALean.Global.Float.EuclideanNorm

@[expose] public section

/-!
# `Zonotope.hausdorffDistBoxOptSq`

CORA's `@zonotope/dH2box` with the method `'wopt'`, a quarter of the squared bound: with `q` the
square of an entry over the squared length of its generator, the rows of `|g| (1 - q)` are added
up, and the squares of these sums are added. A zero generator adds nothing. CORA.cpp returns twice
the square root.

## Inputs
* `Z` – zonotope

## Output
* the sum of squares, every operation rounded up
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Zonotope.hausdorffDistBoxOptSq (Z : Zonotope (Vec 𝕋 n)) : 𝕋 :=
  -- the squared length of every generator
  let len : Fin Z.h → 𝕋 := fun k => sqSumUp fun i => Z.G k i
  -- `|g| (1 - g² / len)`, zero for a zero generator
  let term : Fin n → Fin Z.h → 𝕋 := fun i k =>
    if le (len k) zero then zero
    else mulUp (absolute (Z.G k i))
      (addUp (neg (divDown (mulDown (Z.G k i) (Z.G k i)) (len k))) one)
  sqSumUp fun i => sumUp fun k => term i k

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
