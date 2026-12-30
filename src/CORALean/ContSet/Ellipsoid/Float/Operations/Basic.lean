module

public import CORALean.ContSet.Ellipsoid.Float.Ellipsoid
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.Global.Float.FloatOps
public import CORALean.ContSet.Ellipsoid.Float.Operations.HoldsOffset
public import CORALean.Global.StepOf
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import CORALean.ContSet.Ellipsoid.Float.Operations.CheckQuadForm
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

@[expose] public section

/-!
# `ContSet/Ellipsoid/Float/Operations`: small declarations

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --


namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  `Ellipsoid.ball`  ===================================== --
-- Authors:       Claude Opus 5.5
-- Written:       19-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- CORA's `ellipsoid(eye(n)*r^2)`, the ball of radius `r`: the shape `r²` rounded up. -/
def Ellipsoid.ball (n : ℕ) (r : 𝕋) : Ellipsoid 𝕋 n where
  Q := diagonalBlock fun _ => mulUp r r
  q := fun _ => zero
  I_error := Interval.origin n


-- ====================================  `Ellipsoid.center`  ==================================== --
-- Authors:       Claude Opus 5.5
-- Written:       02-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- CORA's `@ellipsoid/center` returns the field `q`: the stored center, in `𝕋`. -/
def Ellipsoid.center (E : Ellipsoid 𝕋 n) : Vec 𝕋 n := E.q


-- ==================================  `Ellipsoid.checkClose`  ================================== --
-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Whether two matrices agree up to a tolerance. -/
def Ellipsoid.checkClose {m : ℕ} (tol : ℚ) (X Y : Matrix (Fin m) (Fin m) ℚ) : Bool :=
  (∀ i j, |X i j - Y i j| ≤ tol * (1 + ∑ k, ∑ l, |Y k l|) : Bool)


-- ==================================  `Ellipsoid.checkGram`  =================================== --
-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Whether generators reproduce a shape matrix, `Gᵀ G = Q`. -/
def Ellipsoid.checkGram (tol : ℚ) (Q : Matrix (Fin n) (Fin n) ℚ) (G : List (Fin n → ℚ)) : Bool :=
  Ellipsoid.checkClose tol (fun i j => (G.map fun g => g i * g j).sum) Q


-- =================================  `Ellipsoid.checkPolygon`  ================================= --
-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Whether points lie on the boundary of an ellipsoid, up to a tolerance. -/
def Ellipsoid.checkPolygon (tol : ℚ) (Q : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (V : List (Fin n → ℚ)) : Bool :=
  (0 ≤ tol && tol < 1 && !V.isEmpty : Bool) &&
    V.all fun x => Ellipsoid.checkQuadForm tol Q (x - q) 1


-- ===================================  `Ellipsoid.enclose₂`  =================================== --
-- Authors:       Claude Opus 5.5
-- Written:       04-October-2026
-- Last update:   ---
-- Reviewed:      15-October-2026 (Tobias Ladner)

/-- CORA's `enclose(E, E2)`, `convHull(E, E2)`: the hull `orOA` of the two ellipsoids, an argument
owing the contract that its result contains both (CORA's SDP-solver `or(E, E2, 'outer')`). -/
def Ellipsoid.enclose₂ (orOA : Ellipsoid 𝕋 n → Ellipsoid 𝕋 n → Ellipsoid 𝕋 n)
    (E E2 : Ellipsoid 𝕋 n) : Ellipsoid 𝕋 n :=
  orOA E E2


-- ====================================  `Ellipsoid.formQ`  ===================================== --
-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The value `vᵀ M v` of a rational form. -/
def Ellipsoid.formQ (M : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) : ℚ :=
  ∑ i, ∑ j, v i * M i j * v j


-- ===============================  `Ellipsoid.homogeneousForm`  ================================ --
-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- A quadratic function as a matrix. -/
def Ellipsoid.homogeneousForm (c : ℚ) (h : Fin n → ℚ) (P : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of (Fin.cons (Fin.cons c fun j => -h j) fun i => Fin.cons (-h i) (P i))


-- ===================================  `Ellipsoid.quadDown`  =================================== --
-- Authors:       Claude Opus 5.5
-- Written:       15-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `aᵀ Q a` rounded down, as `quadUp` from the other side. -/
def Ellipsoid.quadDown (E : Ellipsoid 𝕋 n) (a : Vec 𝕋 n) : 𝕋 :=
  sumDown fun i =>
    minimum (mulDown (a i) (mulVecDown E.Q a i)) (mulDown (a i) (mulVecUp E.Q a i))


-- ====================================  `Ellipsoid.quadUp`  ==================================== --
-- Authors:       Claude Opus 5.5
-- Written:       15-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `aᵀ Q a` rounded up: `Q a` between its two roundings, each coordinate's product with `aᵢ` at
the end of the bracket that makes it larger. -/
def Ellipsoid.quadUp (E : Ellipsoid 𝕋 n) (a : Vec 𝕋 n) : 𝕋 :=
  sumUp fun i => maximum (mulUp (a i) (mulVecDown E.Q a i)) (mulUp (a i) (mulVecUp E.Q a i))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
