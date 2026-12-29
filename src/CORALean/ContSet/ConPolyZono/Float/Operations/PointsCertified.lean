module

public import CORALean.ContSet.ConPolyZono.Float.ConPolyZono
public import CORALean.Global.Float.Interfaces
public import CORALean.Global.StepOf
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Points of a constrained polynomial zonotope, each checked at its factors

CORA.cpp's random points of a constrained polynomial zonotope while its programs are checked: the
search for factors on the constraints ends with factors that miss them by rounding. Over the
rationals, the factors of every point lie in the unit box, miss no constraint by more than `tol`
times the size of its row, and give the point up to `tol`, or that share of a coordinate.

## Inputs
* `cPZ` – constrained polynomial zonotope
* `tol` – the tolerance
* `P` – the points
* `X` – for each point its factors, the dependent ones first

## Output
* the points, none if one of them fails the check
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The value `∑ₗ gₗ ∏ₖ αₖ ^ Eₖₗ`. -/
@[step_of ConPolyZono.pointsCertified]
def ConPolyZono.step_monomials {p h : ℕ} (g : Fin h → ℚ) (E : Fin p → Fin h → ℕ) (α : Fin p → ℚ) :
    ℚ := ∑ l, g l * ∏ k, α k ^ E k l

/-- Whether the factors `α`, `β` are proved to be those of the point `y`, up to `t`. -/
@[step_of ConPolyZono.pointsCertified]
def ConPolyZono.step_near (cPZ : ConPolyZono 𝕋 (Vec 𝕋 n)) (t : ℚ) (y : Vec 𝕋 n) (α : Fin cPZ.p → ℚ)
    (β : Fin cPZ.qI → ℚ) : Bool :=
  let q := fun x : 𝕋 => ToRat.toRat x
  (List.finRange cPZ.p).all (fun k => (|α k| ≤ 1 : Bool)) &&
  (List.finRange cPZ.qI).all (fun j => (|β j| ≤ 1 : Bool)) &&
  -- the constraints, in the size of their row
  (List.finRange cPZ.cons.m).all (fun r =>
    (|step_monomials (fun l => q (cPZ.cons.A r l)) cPZ.cons.R α - q (cPZ.cons.b r)| ≤
      t * (|q (cPZ.cons.b r)| + ∑ l, |q (cPZ.cons.A r l)|) : Bool)) &&
  (List.finRange n).all fun i =>
    (|q (cPZ.c i) + step_monomials (fun l => q (cPZ.G l i)) cPZ.E α +
      ∑ j, q (cPZ.GI j i) * β j - q (y i)| ≤ t * max 1 |q (y i)| : Bool)


-- =====================================  MAIN DEFINITION  ====================================== --

def ConPolyZono.pointsCertified (cPZ : ConPolyZono 𝕋 (Vec 𝕋 n)) (tol : 𝕋) (P : Array (Vec 𝕋 n))
    (X : Array (Array 𝕋)) : Option (Array (Vec 𝕋 n)) :=
  if (List.range P.size).all fun k =>
      let x := fun j : ℕ => ToRat.toRat ((X.getD k #[]).getD j zero)
      cPZ.step_near (ToRat.toRat tol) (P.getD k fun _ => zero) (fun j => x j)
        fun j => x (cPZ.p + j)
  then some P else none

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
