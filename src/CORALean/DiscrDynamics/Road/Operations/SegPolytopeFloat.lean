module

public import CORALean.DiscrDynamics.Road.Operations.LanePointFloat

@[expose] public section

/-!
# A corner of a segment of a lane

One corner of CORA.cpp's `segment_polytope`: the path point moved across the lane, at right angles
to the heading there, to a border of the deviation segment.

## Inputs
* `cos` – cosine
* `sin` – sine
* `pi` – the number π
* `width` – width of the lane
* `count` – number of deviation segments
* `e` – border between deviation segments
* `p` – path point
* `a` – heading there

## Output
* the corner of the segment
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

/-- The path point moved by `e - count/2` segments across the heading. -/
def Road.segPolytopeFloat (cos sin : 𝕋 → 𝕋) (pi width count e : 𝕋) (p : 𝕋 × 𝕋) (a : 𝕋) :
    𝕋 × 𝕋 :=
  let half : 𝕋 := FloatOps.half one
  Road.lanePointFloat cos sin (addUp a (neg (mulUp half pi))) (addUp e (neg (mulUp half count)))
    (divUp width count) p.1 p.2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
