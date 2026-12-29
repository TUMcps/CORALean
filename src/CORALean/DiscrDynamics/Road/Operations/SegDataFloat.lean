module

public import CORALean.DiscrDynamics.Road.Operations.LanePointFloat

@[expose] public section

/-!
# The pose of a segment of a lane

CORA.cpp's `segment_pose`: the middle of the chord moved across the lane, at right angles to the
heading at its start.

## Inputs
* `cos` – cosine
* `sin` – sine
* `pi` – the number π
* `width` – width of the lane
* `count` – number of deviation segments
* `d` – deviation segment
* `p₀` – start of the chord
* `p₁` – end of the chord
* `a` – heading at the start

## Output
* the center of the pose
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

/-- The middle of the chord moved by `d + 1/2 - count/2` segments across the heading `a`. -/
def Road.segDataFloat (cos sin : 𝕋 → 𝕋) (pi width count d : 𝕋) (p₀ p₁ : 𝕋 × 𝕋) (a : 𝕋) :
    𝕋 × 𝕋 :=
  let half : 𝕋 := FloatOps.half one
  -- the middle of the chord
  let x := addUp p₀.1 (mulUp half (addUp p₁.1 (neg p₀.1)))
  let y := addUp p₀.2 (mulUp half (addUp p₁.2 (neg p₀.2)))
  -- across the lane
  Road.lanePointFloat cos sin (addUp a (neg (mulUp half pi)))
    (addUp (addUp d half) (neg (mulUp half count))) (divUp width count) x y

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
