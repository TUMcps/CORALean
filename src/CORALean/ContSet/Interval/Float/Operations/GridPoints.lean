module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `gridPoints`: the product of equally spaced values

Per dimension `(lo, hi, s)` the values `lo + (hi - lo) * k / (s - 1)` for `k < s`, or the midpoint
for `s = 1` or `lo = hi`, in CORA.cpp's order; the grid is their product, the last dimension
fastest. With a dimension whose bounds are not ordered the box is empty and so is the grid.

## Inputs
* `dims` – per dimension the bounds and the number of values

## Output
* the list of grid points
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- A number of steps as a scalar, by repeated addition of one. -/
@[step_of Interval.gridPoints]
def Interval.step_countGrid (k : ℕ) : 𝕋 :=
  (List.range k).foldl (fun a _ => addUp a one) zero

/-- The values of one dimension. -/
@[step_of Interval.gridPoints]
def Interval.step_valuesGrid (lo hi : 𝕋) (s : ℕ) : List 𝕋 :=
  if (le lo hi && le hi lo) || s == 1 then
    [divUp (addUp lo hi) (Interval.step_countGrid 2)]
  else (List.range s).map fun k =>
    addUp lo (divUp (mulUp (addUp hi (neg lo)) (Interval.step_countGrid k))
      (Interval.step_countGrid (s - 1)))


-- =====================================  MAIN DEFINITION  ====================================== --

def Interval.gridPoints (dims : List (𝕋 × 𝕋 × ℕ)) : List (List 𝕋) :=
  -- an empty box has no point
  if dims.all fun d => le d.1 d.2.1 then
    dims.foldr (fun d points =>
      (Interval.step_valuesGrid d.1 d.2.1 d.2.2).flatMap fun v => points.map (v :: ·)) [[]]
  else []

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
