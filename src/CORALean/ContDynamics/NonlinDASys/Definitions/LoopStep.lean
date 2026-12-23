module

public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Zonotope.Float.Operations.Basic

@[expose] public section

/-!
# The records of the float step of a differential-algebraic system

An `AlgRelation` ties the algebraic variables to the state by a stored affine map and a box: `y ∈
y✱ - S (x - x✱) + W`. A `LoopPoint` is what a step is given to linearize with, a point and three
matrices; any values are sound, those of the linearization at a consistent point, `N ≈ F⁻¹`, `S ≈
F⁻¹ D`, `M ≈ C F⁻¹`, make `W` small. A `LoopStep` is what a step returns.

## Inputs
* `𝕋` – scalar type
* `n` – number of states
* `p` – number of algebraic variables

## Output
* the relation, the point and the step
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float Matrix

variable {𝕋 : Type} {n p : ℕ}


-- ========================================  MAIN TYPE  ========================================= --

/-- The algebraic variables near an affine function of the state: `y ∈ y✱ - S (x - x✱) + W`. -/
structure NonlinDASys.AlgRelation (𝕋 : Type) (n p : ℕ) where
  xs : Vec 𝕋 n
  ys : Vec 𝕋 p
  S : Mat 𝕋 p n
  W : Interval (Vec 𝕋 p)

/-- The state `x` and the algebraic variables `y` are in the relation. -/
def NonlinDASys.AlgRelation.Holds [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]
    (r : NonlinDASys.AlgRelation 𝕋 n p) (x : Vec ℝ n) (y : Vec ℝ p) : Prop :=
  y - toRealVec r.ys + toRealMat r.S *ᵥ (x - toRealVec r.xs) ∈ r.W.toSet

/-- The point and the matrices a step linearizes with, no property of them assumed. -/
structure NonlinDASys.LoopPoint (𝕋 : Type) (n p : ℕ) where
  xs : Vec 𝕋 n
  ys : Vec 𝕋 p
  M : Mat 𝕋 n p
  N : Mat 𝕋 p p
  S : Mat 𝕋 p n

/-- The states over a step and at its end, the relation that holds over it, and the bounds of the
abstraction error and of the relation's box, the next step's guesses. -/
structure NonlinDASys.LoopStep (𝕋 : Type) (n p : ℕ) where
  Rti : Zonotope (Vec 𝕋 n)
  Rtp : Zonotope (Vec 𝕋 n)
  rel : NonlinDASys.AlgRelation 𝕋 n p
  errX : Vec 𝕋 n
  errY : Vec 𝕋 p

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
