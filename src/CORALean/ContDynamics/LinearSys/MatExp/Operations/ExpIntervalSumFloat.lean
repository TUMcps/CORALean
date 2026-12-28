module

public import CORALean.Global.StepOf
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.InvFactorialBoundsFloat
public import CORALean.ContDynamics.LinearSys.Operations.ExponentialRemainderFloat
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.Smul

@[expose] public section

/-!
# The exponential of an interval matrix as CORA.cpp computes it

`expm_independent.cpp`, CORA's `expmInd` [1, Sec. 3.1]: the powers `A, A A, ...`, each the previous
one times `A`, scaled by `1 / i!` and added to the identity one after the other, then the remainder
of the series.

## Inputs
* `A` – interval matrix
* `η` – order of the series

## Output
* interval matrix enclosing the exponential, `none` if the remainder has no halvings

## References

* [1] [M. Althoff, B. H. Krogh and O. Stursberg. "Analyzing Reachability of Linear Dynamic Systems
      with Parametric Uncertainties". Modeling, Design, and Simulation of Systems with
      Uncertainties,
      2011.](../../../../../../references/2011/althoff-reachability-parametric-uncertainties.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The power `A^(k+1)`, multiplied from the right. -/
@[step_of MatExp.expIntervalSum]
def MatExp.step_powerRight (A : Interval (Mat 𝕋 n n)) : ℕ → Interval (Mat 𝕋 n n)
  | 0 => A
  | k + 1 => (Interval.matMul (MatExp.step_powerRight A k) A).materialiseMat

/-- The partial sum up to order `k`. -/
@[step_of MatExp.expIntervalSum]
def MatExp.step_intervalPartialSum (A : Interval (Mat 𝕋 n n)) : ℕ → Interval (Mat 𝕋 n n)
  | 0 => Interval.point (diagonalBlock fun _ => one)
  | k + 1 => Interval.matPlus (MatExp.step_intervalPartialSum A k)
      (Interval.smul (MatExp.invFactorialBounds (k + 1)).inf
        (MatExp.invFactorialBounds (k + 1)).sup (MatExp.step_powerRight A k))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The series of the exponential with its remainder. -/
def MatExp.expIntervalSum (A : Interval (Mat 𝕋 n n)) (η : ℕ) : Option (Interval (Mat 𝕋 n n)) :=
  (MatExp.exponentialRemainder A η).map
    (Interval.matPlus (MatExp.step_intervalPartialSum A η))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
