module

public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The powers of a matrix with one parameter, by the powers of the parameter

The recurrence of [1, Thm. 1]: `(C + β G)ⁱ = ∑ₗ βˡ Fᵢₗ` with `Fᵢ₊₁,ₗ = Fᵢ,ₗ₋₁ G + Fᵢₗ C`. A power
`i` has `i + 1` coefficients, where the product of matrix zonotopes has `2ⁱ - 1` generators, and all
powers up to `η` take `η (η + 1)` matrix products. Every coefficient is an interval matrix, which at
exact arithmetic is a point.

## Inputs
* `C` – interval matrix of the center
* `G` – interval matrix of the generator

## Output
* for every power up to the order, its coefficients by the powers of the parameter

## References

* [1] [M. Althoff and J. M. Dolan. "Reachability Computation of Low-Order Models for the Safety
      Verification of High-Order Road Vehicle Models". 2012 American Control Conference (ACC),
      2012.](../../../../../../references/2012/althoff-acc-low-order-models.md)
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

/-- The coefficients of `β⁰, …, β^{i+1}` in the next power from those of the power before:
`P[l-1] G + P[l] C`. -/
@[step_of MatExp.oneParamPowers]
def MatExp.step_nextPower (C G : Interval (Mat 𝕋 n n)) (P : List (Interval (Mat 𝕋 n n))) :
    List (Interval (Mat 𝕋 n n)) :=
  let O : Interval (Mat 𝕋 n n) := Interval.point fun _ _ => zero
  (List.range (P.length + 1)).map fun l =>
    let PC := Interval.matMul (P.getD l O) C
    (if l = 0 then PC
      else Interval.matPlus (Interval.matMul (P.getD (l - 1) O) G) PC).materialiseMat


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The coefficients of the powers `0, …, η` of `C + β G`. -/
def MatExp.oneParamPowers (C G : Interval (Mat 𝕋 n n)) : ℕ → List (List (Interval (Mat 𝕋 n n)))
  | 0 => [[Interval.point (diagonalBlock fun _ => one)]]
  | i + 1 =>
    let Ps := MatExp.oneParamPowers C G i
    Ps ++ [MatExp.step_nextPower C G (Ps.getD i [])]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
