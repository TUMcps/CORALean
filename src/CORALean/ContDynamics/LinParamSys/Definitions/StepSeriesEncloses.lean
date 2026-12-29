module

public import CORALean.ContDynamics.LinParamSys.Definitions.StepSeries
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExponentialRemainder

@[expose] public section

/-!
# A series encloses the exponential of a matrix

What the steps read of a `LinParamSys.StepSeries` at the matrix `P = r A` of a run: its
exponential in the sum of the two parts, its powers in the powers, and the remainder of a box that
holds it in the remainder.

## Inputs
* `S` – series of a step
* `P` – matrix of the step

## Output
* the four statements
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float NormedSpace
open scoped Pointwise

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ========================================  MAIN TYPE  ========================================= --

/-- The series `S` holds the exponential of `P`, its powers and a remainder past them. -/
structure LinParamSys.StepSeries.Encloses (S : LinParamSys.StepSeries 𝕋 n) (P : Mat ℝ n n) :
    Prop where
  exp_mem : exp P ∈ S.zono.toSet + S.rest.toSet
  zono_mem (k : ℕ) (hk : k < S.zonoPowers.length) : P ^ (k + 1) ∈ S.zonoPowers[k].toSet
  int_mem (k : ℕ) (hk : k < S.intPowers.length) :
    P ^ (S.zonoPowers.length + k + 1) ∈ S.intPowers[k].toSet
  two_le : 2 ≤ S.zonoPowers.length + S.intPowers.length
  rem_subset : ∃ X : Real.Interval (Mat ℝ n n), P ∈ X.toSet ∧
    (Real.MatExp.exponentialRemainder X
      (S.zonoPowers.length + S.intPowers.length)).toSet ⊆ S.rem.toSet

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
