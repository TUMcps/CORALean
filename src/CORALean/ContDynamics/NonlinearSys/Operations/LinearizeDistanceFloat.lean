module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynModelFloat

@[expose] public section

/-!
# `NonlinearSys.linearizeDistanceFloat`

How far a computed linearization `(f₀, A, B)` of the field given as trees lies from the exact value
and Jacobians at a point `(x, u)`: the enclosures of `dynModelFloat` at the point boxes, and each
entry's distance to the enclosure's ends, rounded up.

## Inputs
* `p` – the tuning of the elementary functions
* `f` – the tree of each component
* `x` – the expansion point of the states
* `u` – the expansion point of the inputs
* `f₀` – the computed value
* `A` – the computed state Jacobian
* `B` – the computed input Jacobian

## Output
* the bound on every entry of the difference; `none` where a tree or a derivative is not certified
  smooth at the point
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- An upper bound on the distance of `a` from every number of `[lo, hi]`. -/
@[step_of NonlinearSys.linearizeDistanceFloat]
def NonlinearSys.step_farthestFloat (a lo hi : 𝕋) : 𝕋 :=
  maximum (subUp a lo) (subUp hi a)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- An upper bound on every `|f₀ - f(x, u)|`, `|A - ∂f/∂x|` and `|B - ∂f/∂u|`. -/
def NonlinearSys.linearizeDistanceFloat (p : ℕ) (f : Fin n → DynExpr 𝕋) (x : Vec 𝕋 n)
    (u : Vec 𝕋 m) (f₀ : Vec 𝕋 n) (A : Mat 𝕋 n n) (B : Mat 𝕋 n m) : Option 𝕋 :=
  let fm := NonlinearSys.dynModelFloat p n m f
  let X := Interval.point x; let U := Interval.point u
  if !fm.dom X U then none else
  let F := fm.f X U; let Jx := fm.jacX X U; let Ju := fm.jacU X U    -- the enclosures
  some (maximumOver fun i : Fin n =>
    maximum (NonlinearSys.step_farthestFloat (f₀ i) (F.inf i) (F.sup i))
      (maximum
        (maximumOver fun j => NonlinearSys.step_farthestFloat (A i j) (Jx.inf i j) (Jx.sup i j))
        (maximumOver fun j => NonlinearSys.step_farthestFloat (B i j) (Ju.inf i j) (Ju.sup i j))))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
