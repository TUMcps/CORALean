module

public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.Global.Float.Interfaces
public import CORALean.Global.LinProg.Certify.Operations.SolveQ

@[expose] public section

/-!
# `Zonotope.containsBoxSolved`: a box of points certified inside a zonotope

One `β` for the whole box: exact elimination over ℚ solves `G β = m - c - e` at the box's midpoint
`m` and the midpoint `e` of the error box, free parameters zero. Then `|βⱼ| ≤ 1` and, coordinate by
coordinate, the box less `c + G β` must lie in the error box, all in ℚ. It also certifies a flat
zonotope. Sufficient only: `false` refutes nothing.

## Inputs
* `Z` – zonotope
* `lo` – lower corner of the box
* `hi` – upper corner

## Output
* true when every point of the box is certified inside the zonotope
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- One solved `β` with `|β| ≤ 1` that leaves the whole box within the error box. -/
def Zonotope.containsBoxSolved (Z : Zonotope (Vec 𝕋 n)) (lo hi : Vec 𝕋 n) : Bool :=
  let q : 𝕋 → ℚ := ToRat.toRat
  -- 1. the rows `G` and the right side at the two midpoints
  let M : Array (Array ℚ) := Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin Z.h => q (Z.G j i)
  let t : Array ℚ := Array.ofFn fun i : Fin n =>
    (q (lo i) + q (hi i)) / 2 - q (Z.c i) - (q (Z.I_error.inf i) + q (Z.I_error.sup i)) / 2
  -- 2. a solution, checked
  match LinProg.solveQ M t Z.h with
  | none => false
  | some β =>
    let b : Fin Z.h → ℚ := fun j => β.getD j.val 0
    ((List.finRange Z.h).all fun j => (|b j| ≤ 1 : Bool))
      && (List.finRange n).all fun i =>
        let s := q (Z.c i) + ∑ j, q (Z.G j i) * b j
        (q (Z.I_error.inf i) ≤ q (lo i) - s ∧ q (hi i) - s ≤ q (Z.I_error.sup i) : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
