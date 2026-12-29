module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# Whether two rectangles meet, by separating axes

CORA.cpp's `Rectangle::is_intersecting`: the corners of both projected on the directions along and
across each; the rectangles are reported apart if the projections are apart on one of the four.

## Inputs
* `cos` – cosine
* `sin` – sine
* `pi` – the number π
* `a` – first rectangle as (width, height, orientation, x, y)
* `b` – second rectangle

## Output
* false if an axis separates them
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

/-- `false` exactly if the corners separate on one of the four axes. -/
def Road.rectangleIsIntersecting (cos sin : 𝕋 → 𝕋) (pi : 𝕋) (a b : 𝕋 × 𝕋 × 𝕋 × 𝕋 × 𝕋) : Bool :=
  -- the four corners of a rectangle, turned and moved
  let corners := fun r : 𝕋 × 𝕋 × 𝕋 × 𝕋 × 𝕋 =>
    let w := FloatOps.half r.1
    let h := FloatOps.half r.2.1
    let c := cos r.2.2.1
    let s := sin r.2.2.1
    [(w, h), (w, neg h), (neg w, neg h), (neg w, h)].map fun l =>
      (addUp (addUp (mulUp c l.1) (neg (mulUp s l.2))) r.2.2.2.1,
        addUp (addUp (mulUp s l.1) (mulUp c l.2)) r.2.2.2.2)
  -- the directions along and across each
  let quarter := mulUp (FloatOps.half one) pi
  let axes := [a.2.2.1, addUp a.2.2.1 quarter, b.2.2.1, addUp b.2.2.1 quarter].map fun t =>
    (cos t, sin t)
  -- apart on an axis: every projection of one below every projection of the other
  !axes.any fun d =>
    let project := fun p : 𝕋 × 𝕋 => addUp (mulUp d.1 p.1) (mulUp d.2 p.2)
    let below := fun p q : List (𝕋 × 𝕋) =>
      p.all fun x => q.all fun y => !le (project y) (project x)
    below (corners a) (corners b) || below (corners b) (corners a)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
