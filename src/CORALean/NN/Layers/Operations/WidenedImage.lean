module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.Float.Interfaces
public import CORALean.Global.StepOf
public import CORALean.ContSet.Interval.Float.Interval

@[expose] public section

/-!
# The image of a box under an affine map, widened by the rounding

CORA.cpp's `aux_box_image`: the center's image `W m + b` of the box's middle, minus and plus the
radii's image `r = |W| ρ` and a margin `w (|W| |m| + |b| + r)`, `w` the caller's share for the
rounding of the reference. The gaps of the directed roundings are added, `0` at nearest.

## Inputs
* `w` – the margin's share
* `W` – the matrix
* `b` – the offset
* `lo` – the box's lower ends
* `hi` – its upper ends

## Output
* a box holding `W t + b` for every `t` of the box
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {m n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The middle `(lo + hi) / 2`, rounded down. -/
@[step_of widenedImage]
def step_boxMid (lo hi : Vec 𝕋 n) : Vec 𝕋 n := fun j => half (addDown (lo j) (hi j))

/-- The radius `(hi - lo) / 2` plus the middle's rounding, rounded up. -/
@[step_of widenedImage]
def step_boxRad (lo hi : Vec 𝕋 n) : Vec 𝕋 n := fun j =>
  addUp (half (subUp (hi j) (lo j))) (half (subUp (addUp (lo j) (hi j)) (addDown (lo j) (hi j))))

/-- The half-width `r + w (|W| |m| + |b| + r)` plus the center's rounding, `r = |W| ρ`. -/
@[step_of widenedImage]
def step_boxWidth (w : 𝕋) (W : Mat 𝕋 m n) (b : Vec 𝕋 m) (lo hi : Vec 𝕋 n) (i : Fin m) : 𝕋 :=
  let mid := step_boxMid lo hi
  let absW := fun j => absolute (W i j)
  let r := dotUp absW (step_boxRad lo hi)
  let margin := mulUp (addUp (addUp (dotUp absW fun j => absolute (mid j)) (absolute (b i))) r) w
  let cost := subUp (addUp (dotUp (W i) mid) (b i)) (addDown (dotDown (W i) mid) (b i))
  addUp (addUp r margin) cost


-- =====================================  MAIN DEFINITION  ====================================== --

def widenedImage (w : 𝕋) (W : Mat 𝕋 m n) (b : Vec 𝕋 m) (lo hi : Vec 𝕋 n) : Interval (Vec 𝕋 m) :=
  let c := fun i => addDown (dotDown (W i) (step_boxMid lo hi)) (b i)
  ⟨fun i => subDown (c i) (step_boxWidth w W b lo hi i),
    fun i => addUp (c i) (step_boxWidth w W b lo hi i)⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
