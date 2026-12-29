module

public import CORALean.Global.StepOf
public import CORALean.ContSet.Ellipsoid.Float.Operations.ShapeQ
public import CORALean.ContSet.Ellipsoid.Float.Operations.HoldsOffset
public import CORALean.ContSet.Ellipsoid.Float.Operations.HoldsShifted

@[expose] public section

/-!
# Whether an ellipsoid holds a point, a zonotope or an ellipsoid, exactly

CORA.cpp's `Ellipsoid::contains` with a proof, at a tolerance that is only rounding (`shapeQ`). A
zonotope is held iff its corners are, the center and every sum of the generators with signs, as the
ellipsoid is convex; an ellipsoid by `Ellipsoid.holdsShifted`. Data are the stored values, read
exactly.

## Inputs
* `tol` – tolerance
* `Q` – the shape matrix of the ellipsoid
* `S` – the shape matrix of the ellipsoid that is to be held, none for a point or a zonotope
* `d` – the center of the set less that of the ellipsoid
* `gs` – the generators of the zonotope, none for a point or an ellipsoid

## Output
* whether the set is proved inside
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether every corner is held, the set of the shape `S` about it included. -/
@[step_of Ellipsoid.containsExact]
def Ellipsoid.step_corners (Q : Matrix (Fin n) (Fin n) ℚ)
    (S : Option (Matrix (Fin n) (Fin n) ℚ)) : (Fin n → ℚ) → List (Fin n → ℚ) → Bool
  | d, [] => match S with
    | none => Ellipsoid.holdsOffset Q d
    | some S => Ellipsoid.holdsShifted Q d S
  | d, g :: gs => Ellipsoid.step_corners Q S (d + g) gs && Ellipsoid.step_corners Q S (d - g) gs


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.containsExact (tol : ℚ) (Q : Matrix (Fin n) (Fin n) ℚ)
    (S : Option (Matrix (Fin n) (Fin n) ℚ)) (d : Fin n → ℚ) (gs : List (Fin n → ℚ)) : Bool :=
  Ellipsoid.step_corners (Ellipsoid.shapeQ tol Q) (S.map (Ellipsoid.shapeQ 0)) d gs

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
