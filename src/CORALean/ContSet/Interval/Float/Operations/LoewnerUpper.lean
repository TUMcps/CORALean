module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.CenterMat
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A matrix above every symmetric matrix of a box

A symmetric matrix `D` with `D - S` positive semidefinite for every symmetric `S` of the box: the
centers, those above the diagonal on both sides of it, and on the diagonal the distances of the
row to its bounds on top, so that `D - S` is diagonally dominant. A covariance that is known only up
to a box is replaced by it.

## Inputs
* `I` – square interval matrix

## Output
* symmetric float matrix above the symmetric members of `I`
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The centers above the diagonal, on both sides of it. -/
@[step_of Interval.loewnerUpper]
def Interval.step_symmetricCenter (I : Interval (Mat 𝕋 n n)) : Mat 𝕋 n n :=
  fun i j => if i ≤ j then I.centerMat i j else I.centerMat j i


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The symmetric centers with the distances of each row to its bounds on the diagonal. -/
def Interval.loewnerUpper (I : Interval (Mat 𝕋 n n)) : Mat 𝕋 n n :=
  let m := (Interval.point (Interval.step_symmetricCenter I)).materialiseMat.inf
  let ρ := fun i j => maximum (subUp (I.sup i j) (m i j)) (subUp (m i j) (I.inf i j))
  fun i j => if i = j then addUp (m i i) (sumUp (ρ i)) else m i j

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
