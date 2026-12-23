module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.MatZonoCorrectionMatrixFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.OneParamPowerBoxesFloat
public import CORALean.ContSet.ContSet.ContSet
public import CORALean.ContSet.Zonotope.Float.Instances

@[expose] public section

/-!
# The free motion over the first step at one uncertain parameter, in floats

`linComb(R, E R) ⊕ F R` as `LinParamSys.timeIntervalZonoFloat`, with the exponential `E` that the
caller has (`MatExp.expmOneParam`, [1, Thm. 1]) and the correction `F` from the boxes of the powers
by the powers of the one parameter. The product `E R` lists the images of the generators of `R`
first, so `linComb` pairs every generator with its own image.

## Inputs
* `A` – matrix zonotope of the system, one generator
* `E` – matrix zonotope of the exponential over the step
* `Δt` – step size
* `η` – Taylor order
* `R` – initial zonotope

## Output
* zonotope of the free motion over the step

## References

* [1] [M. Althoff and J. M. Dolan. "Reachability Computation of Low-Order Models for the Safety
      Verification of High-Order Road Vehicle Models". 2012 American Control Conference (ACC),
      2012.](../../../../../references/2012/althoff-acc-low-order-models.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `linComb(R, E R) ⊕ F R`, `E` the exponential over the step. -/
def LinParamSys.timeIntervalOneParamFloat (A E : Zonotope (Mat 𝕋 n n)) (Δt : 𝕋) (η : ℕ)
    (R : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  let P := MatExp.oneParamPowerBoxes A η                                 -- the boxes of Aⁱ
  let F := MatExp.matZonoCorrectionMatrix A
    (fun i => P.getD i (Interval.point fun _ _ => zero)) Δt η
  LinComb.linComb R (Mtimes.mtimes (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) E R) ⊞
    Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) F R

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
