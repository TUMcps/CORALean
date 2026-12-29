module

public import CORALean.Global.StepOf
public import CORALean.ContSet.Ellipsoid.Float.Operations.Basic
public import CORALean.ContSet.Ellipsoid.Float.Operations.ShapeQ
public import CORALean.Global.LinProg.Certify.Operations.SolveQ
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Whether two ellipsoids meet, exactly

The ellipsoids of the shapes `Q₁` about `0` and `Q₂` about `d`. For `p` in `(0, 1)` and `y` with
`(Q₁ / p + Q₂ / (1 - p)) y = d` the point `Q₁ y / p` minimizes the measures of both, weighted by `p`
and `1 - p`; their values there are `f₁` and `f₂`, the weighted one is `dᵀ y`. Above one, no point
lies in both, and `y` separates them; with neither `f` above one the point lies in both; else `p` is
bisected toward the larger.

## Inputs
* `tol` – how far above one the weighted measure must be
* `Q₁` – the shape matrix of the first
* `Q₂` – the shape matrix of the second
* `d` – the center of the second less that of the first

## Output
* `false` only if they are proved apart; `true` after 60 steps without a decision
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The search between `lo` and `hi`. -/
@[step_of Ellipsoid.meetsShifted]
def Ellipsoid.step_weigh (tol : ℚ) (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) :
    ℕ → ℚ → ℚ → Bool
  | 0, _, _ => true
  | k + 1, lo, hi =>
    let p := (lo + hi) / 2
    let M := Array.ofFn fun i => Array.ofFn fun j => Q₁ i j / p + Q₂ i j / (1 - p)
    match LinProg.solveQ M (Array.ofFn d) n with
    | none => true
    | some x =>
      let y : Fin n → ℚ := fun i => x.getD i 0
      let q₁ := Ellipsoid.formQ Q₁ y
      let q₂ := Ellipsoid.formQ Q₂ y
      let v := ∑ i, d i * y i
      -- `y` separates them
      if 1 + tol < v ∧ v = q₁ / p + q₂ / (1 - p) then false
      -- the point lies in both
      else if q₁ / p ^ 2 ≤ 1 ∧ q₂ / (1 - p) ^ 2 ≤ 1 then true
      else if q₂ / (1 - p) ^ 2 < q₁ / p ^ 2 then Ellipsoid.step_weigh tol Q₁ Q₂ d k p hi
      else Ellipsoid.step_weigh tol Q₁ Q₂ d k lo p


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.meetsShifted (tol : ℚ) (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) :
    Bool :=
  Ellipsoid.step_weigh tol (Ellipsoid.shapeQ 0 Q₁) (Ellipsoid.shapeQ 0 Q₂) d 60 0 1

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
