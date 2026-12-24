module

public import CORALean.ContDynamics.LinearSys.LinearSys
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.IntervalInputTermFloat
public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat

@[expose] public section

/-!
# The sum of the integral terms, stored and certified

The sum `T₀ + … + T_η` of the stored terms in their order, the matrix CORA.cpp applies, together
with an interval matrix that holds the exact sum.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `T` – stored terms

## Output
* stored sum with the interval of the exact one
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The sum of the stored terms and the interval matrix of the exact terms. -/
def LinearSys.integralSumNear (sys : LinearSys 𝕋 n) (Δt : 𝕋) (T : ℕ → Mat 𝕋 n n) :
    ℕ → Mat 𝕋 n n × Interval (Mat 𝕋 n n)
  | 0 => (T 0, MatExp.intervalInputTerm (Interval.point sys.A) Δt 0)
  | i + 1 =>
    let S := sys.integralSumNear Δt T i
    ((Interval.point fun j k => addUp (S.1 j k) (T (i + 1) j k)).materialiseMat.inf,
      (Interval.matPlus S.2 (MatExp.intervalInputTerm (Interval.point sys.A) Δt
          (i + 1))).materialiseMat)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
