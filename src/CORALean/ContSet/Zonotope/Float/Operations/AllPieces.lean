module

public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.ContSet.Zonotope.Float.Operations.SplitLongestGen
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval

@[expose] public section

/-!
# `Zonotope.allPieces`: a test of boxes that splits the set where it does not decide

A test of boxes sees the box of the set, which is larger. Where it does not decide, the zonotope is
halved along its longest generator and it has to pass on both halves, up to `d` times. The boxes of
the pieces cover the set together and are smaller; at `d = 0` the box of the set decides alone.

## Inputs
* `test` – test of a box

## Output
* per largest number `d` of halvings of a piece and zonotope: whether the test passes on boxes that
  cover it
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Zonotope.allPieces (test : Interval (Vec 𝕋 n) → Bool) : ℕ → Zonotope (Vec 𝕋 n) → Bool
  | 0, Z => test Z.interval.materialise
  | d + 1, Z => test Z.interval.materialise ||
    (let P := Z.splitLongestGen
    Zonotope.allPieces test d P.1.materialise && Zonotope.allPieces test d P.2.materialise)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
