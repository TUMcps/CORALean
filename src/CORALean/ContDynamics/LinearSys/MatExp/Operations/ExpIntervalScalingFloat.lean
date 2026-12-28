module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalHornerFloat
public import CORALean.ContSet.Interval.Float.Instances
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Interval.Float.Operations.Smul
public import CORALean.Global.StepOf

@[expose] public section

/-!
# Scaling and squaring of an interval matrix exponential as CORA.cpp computes it

`aux_scaling` of `expm_taylor_horner_scaling.cpp`, CORA's `priv_scalingSquaringHornerTaylorSeries`:
the Horner scheme of `A / 2^s`, then its `2^s`-th power. The series is [1, Sec. 3.1].

## Inputs
* `A` – interval matrix
* `N` – order of the Horner scheme
* `s` – scaling exponent

## Output
* enclosure of the exponential, `none` where the Horner scheme has none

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

/-- `H (H (... H))`, `k + 1` factors. -/
@[step_of MatExp.expIntervalScaling]
def MatExp.step_boxPower (H : Interval (Mat 𝕋 n n)) : ℕ → Interval (Mat 𝕋 n n)
  | 0 => H
  | k + 1 => (Interval.matMul H (MatExp.step_boxPower H k)).materialiseMat


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The Horner scheme of the scaled matrix, squared back. -/
def MatExp.expIntervalScaling (A : Interval (Mat 𝕋 n n)) (N s : ℕ) :
    Option (Interval (Mat 𝕋 n n)) :=
  if !ltStrict zero (nsmulDown (2 ^ s) (one : 𝕋)) then none else
  (MatExp.expIntervalHorner (MatExp.invNatSmul (2 ^ s) A).materialiseMat N).map fun H =>
    MatExp.step_boxPower H (2 ^ s - 1)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
