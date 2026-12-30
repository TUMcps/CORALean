module

public import CORALean.ContSet.Zonotope.Float.Zonotope
public import CORALean.Global.Float.EuclideanNorm

@[expose] public section

/-!
# `Zonotope.hausdorffDistBoxGreedySq`

CORA's `@zonotope/dH2box` with the method `'wgreedy'`, a quarter of the squared bound: from every
generator the first entry of largest magnitude is dropped, the rows of the magnitudes left are
added up, and the squares of these sums are added. CORA.cpp returns twice the square root.

## Inputs
* `Z` – zonotope

## Output
* the sum of squares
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

def Zonotope.hausdorffDistBoxGreedySq (Z : Zonotope (Vec 𝕋 n)) : 𝕋 :=
  -- the first coordinate of largest magnitude of every generator
  let top : Fin Z.h → Option (Fin n) := fun k =>
    (List.finRange n).foldl (fun best i =>
      match best with
      | none => some i
      | some b => if le (absolute (Z.G k i)) (absolute (Z.G k b)) then some b else some i) none
  sqSumUp fun i => sumUp fun k => if top k = some i then zero else absolute (Z.G k i)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
