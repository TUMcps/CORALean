module

public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.Global.Float.Interfaces
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `Zonotope.separates`: a direction that proves two zonotopes apart

CORA.cpp's `aux_separates` (`is_intersecting.cpp`), in its order of operations: with the generators
`[G₁ G₂ tol·I]`, the distance `yᵀ(c₂ - c₁)` rounded down exceeds the sum of the `|yᵀg|` rounded up,
every sum from the first index to the last. The direction `y` is free, whoever proposed it: a
`false` refutes nothing. The error boxes of the two sets add `|yᵢ|` times their radii at the end,
which are `0` for sets without rounding.

## Inputs
* `Z₁` – the first zonotope
* `Z₂` – the second zonotope
* `tol` – how far `Z₂` is enlarged in every coordinate
* `y` – the direction, from `Z₁` towards `Z₂`

## Output
* true when `y` proves that no point of `Z₁` is within `tol` of a point of `Z₂` in every coordinate
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `yᵀ(c₂ - c₁)` rounded down. Of a difference rounded both ways the end with the smaller product
counts: the lower one for `yᵢ ≥ 0`, the upper one for `yᵢ < 0`. -/
@[step_of Zonotope.separates]
def Zonotope.step_centerDistance (Z₁ Z₂ : Zonotope (Vec 𝕋 n)) (y : Vec 𝕋 n) : 𝕋 :=
  (List.finRange n).foldl (fun s i => addDown s (minimum
    (mulDown (y i) (subDown (Z₂.c i) (Z₁.c i))) (mulDown (y i) (subUp (Z₂.c i) (Z₁.c i))))) zero

/-- `|yᵀg|` rounded up: the farther end of the product rounded both ways. -/
@[step_of Zonotope.separates]
def Zonotope.step_generatorReach (y g : Vec 𝕋 n) : 𝕋 :=
  maximum (neg ((List.finRange n).foldl (fun s i => addDown s (mulDown (y i) (g i))) zero))
    ((List.finRange n).foldl (fun s i => addUp s (mulUp (y i) (g i))) zero)

/-- The largest magnitude in side `i` of a box. -/
@[step_of Zonotope.separates]
def Zonotope.step_boxRadius (I : Interval (Vec 𝕋 n)) (i : Fin n) : 𝕋 :=
  maximum (neg (I.inf i)) (I.sup i)


-- =====================================  MAIN DEFINITION  ====================================== --

def Zonotope.separates [SoundFloatArithmetic 𝕋] [ToRat 𝕋] (Z₁ Z₂ : Zonotope (Vec 𝕋 n)) (tol : 𝕋)
    (y : Vec 𝕋 n) : Bool :=
  -- 1. the generators of both sets, then those of the tolerance
  let gens : List (Vec 𝕋 n) := (List.finRange Z₁.h).map Z₁.G ++ (List.finRange Z₂.h).map Z₂.G ++
    (List.finRange n).map (fun k i => if i = k then tol else zero)
  -- 2. how far the sum of the sets reaches along `y`
  let reach := gens.foldl (fun s g => addUp s (Zonotope.step_generatorReach y g)) zero
  -- 3. and their error boxes
  let reach := (List.finRange n).foldl (fun s i => addUp s (mulUp (absolute (y i))
    (addUp (Zonotope.step_boxRadius Z₁.I_error i) (Zonotope.step_boxRadius Z₂.I_error i)))) reach
  -- 4. the centers are strictly farther apart
  (ToRat.toRat reach < ToRat.toRat (Zonotope.step_centerDistance Z₁ Z₂ y) : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
