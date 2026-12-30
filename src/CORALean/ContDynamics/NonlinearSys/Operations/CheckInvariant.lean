module

public import CORALean.ContDynamics.NonlinearSys.Operations.ReachAlgFloat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `checkInvariant`: a verdict `verified` on the proven reach sets

CORA's `verify` answers `verified` for `globally (C x ≤ d)` from its own reach sets. The check
computes the sets of the proven `reachAlgFloat` for the same problem and accepts if there is at
least one, the step size is positive and every set satisfies every row, decided exactly over ℚ.

## Inputs
* `fm` – float Hessian model
* `alg` – abstraction algorithm
* `params` – reachability parameters
* `options` – reachability options
* `C` – rows of the invariant
* `d` – their offsets

## Output
* whether every set satisfies the rows, or none if a step of the reach fails
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m k : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether every point of `Z` satisfies `C z ≤ d`, exactly over ℚ. -/
@[step_of NonlinearSys.FloatHessModel.checkInvariant]
def NonlinearSys.step_checkBelow (C : Fin k → Fin n → ℚ) (d : Fin k → ℚ)
    (Z : Zonotope (Vec 𝕋 n)) : Bool :=
  (∀ i, (∑ j, C i j * ToRat.toRat (Z.c j)) + (∑ g, |∑ j, C i j * ToRat.toRat (Z.G g j)|)
    + (∑ j, |C i j| * max |ToRat.toRat (Z.I_error.inf j)| |ToRat.toRat (Z.I_error.sup j)|)
      ≤ d i : Bool)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether every reach set satisfies `C x ≤ d`. -/
def NonlinearSys.FloatHessModel.checkInvariant (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (alg : NonlinearSys.LinReachAlg)
    (params : Reach.InputParams (Zonotope (Vec 𝕋 n)) (Zonotope (Vec 𝕋 m)) ℚ)
    (options : LinearSys.ReachFloatOptions 𝕋) (C : Fin k → Fin n → ℚ) (d : Fin k → ℚ) :
    Option Bool := do
  let Rs ← fm.reachAlgFloat alg params options                    -- the proven reach sets
  pure ((0 < ToRat.toRat options.Δt : Bool) && !Rs.isEmpty
    && Rs.all (NonlinearSys.step_checkBelow C d))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
