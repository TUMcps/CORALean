module

public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.Global.Tensor

@[expose] public section

/-!
# The rows' lower bounds, the better of two

For the polytopes `rows`, row by row the larger of the bound so far and `bound - b`, rounded down:
CORA.cpp's `aux_crown_lower`.

## Inputs
* `b` – the offsets of the rows
* `rows` – the polytopes to bound
* `bound` – a bound of `A y` per row
* `lower` – the bounds so far, polytope by polytope

## Output
* the bounds, polytope by polytope
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {P K : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def SetBasedNet.betterRows (b : Fin P → Vec 𝕋 K) (rows : Fin P → Bool)
    (bound : Fin P → Fin K → 𝕋) (lower : Array 𝕋) : Array 𝕋 :=
  ((List.finRange P).flatMap fun p => (List.finRange K).map fun i =>
    let v := lower.getD (p.val * K + i.val) zero
    if rows p then maximum v (subDown (bound p i) (b p i)) else v).toArray

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
