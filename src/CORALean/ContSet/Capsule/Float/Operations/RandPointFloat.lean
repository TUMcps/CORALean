module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# A random point of a capsule from its draws

The point of CORA.cpp's `Capsule::rand_point` at its draws: the direction `d = x / ‖x‖` of the draws
`x`, a position `s` on the axis and a share `t` of the radius. A `standard` point is
`(c + g s) + d (r t)`; an `extreme` one is `(c + g sign(g·d)) + d r`, on the boundary.

## Inputs
* `sqrt` – square root
* `extreme` – the type of the point
* `c` – center
* `g` – generator
* `r` – radius
* `x` – draws of the direction
* `s` – position on the axis
* `t` – share of the radius

## Output
* the drawn point of the capsule
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The point along the direction of the draws `x`; `extreme` ignores `s` and `t`. -/
def Capsule.randPointFloat (sqrt : 𝕋 → 𝕋) (extreme : Bool) (c g : Vec 𝕋 n) (r : 𝕋)
    (x : Vec 𝕋 n) (s t : 𝕋) : Vec 𝕋 n :=
  -- the direction of unit length
  let norm := sqrt (sumUp fun i => mulUp (x i) (x i))
  let d : Vec 𝕋 n := fun i => divUp (x i) norm
  -- its side of the axis
  let along := dotUp g d
  let side := if le along zero then (if le zero along then zero else neg one) else one
  -- the point of the axis and the step off it
  let position := if extreme then side else s
  let radius := if extreme then r else mulUp r t
  fun i => addUp (addUp (c i) (mulUp (g i) position)) (mulUp (d i) radius)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
