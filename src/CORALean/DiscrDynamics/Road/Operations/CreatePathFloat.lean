module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# A path of straight segments

CORA.cpp's `create_path`: from the start every segment goes `L` along the heading and then turns by
the change of its piece.

## Inputs
* `cos` – cosine
* `sin` – sine
* `L` – length of a segment
* `start` – heading and point
* `turns` – change of the heading per segment

## Output
* headings and points of the segments
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The states `(a, x, y)`, the start and one after every turn. -/
def Road.createPathFloat (cos sin : 𝕋 → 𝕋) (L : 𝕋) (start : 𝕋 × 𝕋 × 𝕋) (turns : List 𝕋) :
    List (𝕋 × 𝕋 × 𝕋) :=
  turns.scanl (fun s δ =>
    (addUp s.1 δ, addUp s.2.1 (mulUp L (cos s.1)), addUp s.2.2 (mulUp L (sin s.1)))) start

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
