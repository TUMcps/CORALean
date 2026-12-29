module

public import CORALean.DiscrDynamics.Road.Operations.LanePointFloat

@[expose] public section

/-!
# The center of a segment of a lane

CORA.cpp's `segment_centers` of one segment and one deviation segment: the middle of the chord,
moved across the lane, at right angles to the mean of the two headings.

## Inputs
* `cos` – cosine
* `sin` – sine
* `pi` – the number π
* `width` – width of the lane
* `count` – number of deviation segments
* `d` – deviation segment
* `p₀` – start of the chord
* `p₁` – end of the chord
* `a₀` – heading at the start
* `a₁` – heading at the end

## Output
* the center of the segment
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

/-- The middle of the chord moved by `d + 1/2 - count/2` segments across the mean heading. -/
def Road.segCenterFloat (cos sin : 𝕋 → 𝕋) (pi width count d : 𝕋) (p₀ p₁ : 𝕋 × 𝕋)
    (a₀ a₁ : 𝕋) : 𝕋 × 𝕋 :=
  let half : 𝕋 := FloatOps.half one
  -- the middle of the chord and the mean heading
  let x := addUp p₀.1 (mulUp half (addUp p₁.1 (neg p₀.1)))
  let y := addUp p₀.2 (mulUp half (addUp p₁.2 (neg p₀.2)))
  let mean := addUp a₀ (mulUp half (addUp a₁ (neg a₀)))
  -- across the lane
  Road.lanePointFloat cos sin (addUp mean (neg (mulUp half pi)))
    (addUp (addUp d half) (neg (mulUp half count))) (divUp width count) x y

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
