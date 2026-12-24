module

public import CORALean.Global.Float.CeilAt
public import CORALean.Global.Float.Instances.Dyadic.Operations.Basic
public import CORALean.Global.Float.Instances.Dyadic.Operations.ToRat
public import CORALean.Global.Float.NearestDyadic

@[expose] public section

/-!
# CORA.cpp's directed rounding in binary64

The primitives of `scalar_interval.h`, operation by operation: a result rounded to nearest is moved
to the next double where the sign of its error asks for it. The error of a sum is that of Knuth's
two-sum, that of a product and a quotient a fused multiply-add. They are the least double above and
the greatest below (`addUpNear_isLeastAbove` and the others). `divDownNear` differs from CORA.cpp
for a dividend below `2 ^ -900`: the residual can vanish there and the rounded quotient be above
the exact one, so it goes one double down.

## Inputs
* `x` – a double

## Output
* the double, `none` for a divisor that is not positive
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `std::nextafter(x, inf)`: the next double above. -/
def nextUpNear (x : Dyadic 53) : Dyadic 53 := ceilAt 53 (-1074) (x.toRat + 2 ^ (-1075 : ℤ))

/-- `std::nextafter(x, -inf)`: the next double below. -/
def nextDownNear (x : Dyadic 53) : Dyadic 53 := (nextUpNear x.neg).neg

/-- `step_up`: the rounded result `r` moved to the next double above for a positive error. -/
def stepUpNear (r : Dyadic 53) (error : ℚ) : Dyadic 53 := if 0 < error then nextUpNear r else r

/-- `add_up`: the rounded sum, its error by Knuth's two-sum. -/
def addUpNear (a b : Dyadic 53) : Dyadic 53 :=
  let near := fun q : ℚ => (nearestDyadic q).toRat
  let s := near (a.toRat + b.toRat)
  let t := near (s - a.toRat)
  stepUpNear (nearestDyadic (a.toRat + b.toRat))
    (near (near (a.toRat - near (s - t)) + near (b.toRat - t)))

/-- `add_down`. -/
def addDownNear (a b : Dyadic 53) : Dyadic 53 := (addUpNear a.neg b.neg).neg

/-- `sub_up`. -/
def subUpNear (a b : Dyadic 53) : Dyadic 53 := addUpNear a b.neg

/-- `sub_down`. -/
def subDownNear (a b : Dyadic 53) : Dyadic 53 := (addUpNear a.neg b).neg

/-- `mul_up`: the rounded product, its error by a fused multiply-add, scaled by `2 ^ 600` where the
product is below `2 ^ -900`. -/
def mulUpNear (a b : Dyadic 53) : Dyadic 53 :=
  let x := a.toRat
  let y := b.toRat
  let P := nearestDyadic (x * y)
  if ¬ |P.toRat| < 2 ^ (-900 : ℤ) ∨ x = 0 ∨ y = 0 then
    stepUpNear P (nearestDyadic (x * y - P.toRat)).toRat
  else if P.toRat = 0 then
    if (0 < x) = (0 < y) then ⟨1, -1074⟩ else P
  else
    let small := (if |x| < |y| then x else y) * 2 ^ 600
    let other := if |x| < |y| then y else x
    stepUpNear P (nearestDyadic (small * other - P.toRat * 2 ^ 600)).toRat

/-- `mul_down`. -/
def mulDownNear (a b : Dyadic 53) : Dyadic 53 := (mulUpNear a.neg b).neg

/-- `div_down`: the rounded quotient, the next double below where its product with `b` is above
`a`, and always for a nonzero `a` below `2 ^ -900`, whose residual may vanish. -/
def divDownNear (a b : Dyadic 53) : Option (Dyadic 53) :=
  let x := a.toRat
  let y := b.toRat
  if ¬ 0 < y then none else
    let q := nearestDyadic (x / y)
    if x ≠ 0 ∧ |x| < 2 ^ (-900 : ℤ) then some (nextDownNear q)
    else some (stepUpNear q.neg (nearestDyadic (q.toRat * y - x)).toRat).neg

variable {p : ℕ} {emin : ℤ}

/-- `widen`: one double outward at both ends. -/
def widenNear (I : Dyadic 53 × Dyadic 53) : Dyadic 53 × Dyadic 53 :=
  (nextDownNear I.1, nextUpNear I.2)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
