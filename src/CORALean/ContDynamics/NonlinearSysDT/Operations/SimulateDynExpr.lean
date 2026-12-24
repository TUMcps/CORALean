module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprIsRegularCheck
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `NonlinearSysDT.simulateDynExpr`

CORA's `nonlinearSysDT/simulate` for a field and an output equation given as trees: the boxes of
the trees step by step, as `simulateBoxFloat`, each accepted only where the tree is certified on
the box. At a rounding that is the same both ways the ends are the numbers of a plain run.

## Inputs
* `κ` – tuning of the interval functions
* `f` – trees of the field
* `g` – trees of the output
* `x₀` – initial state
* `u` – input signal
* `K` – number of time points

## Output
* boxes of states and outputs, if every tree is certified
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m r : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The boxes of the trees over `X` and `U`, none if one is not certified on them. -/
@[step_of NonlinearSysDT.simulateDynExpr]
def NonlinearSysDT.step_evalTrees [ToRat 𝕋] (κ : ℕ) (f : Fin r → DynExpr 𝕋)
    (X : Interval (Vec 𝕋 n)) (U : Interval (Vec 𝕋 m)) : Option (Interval (Vec 𝕋 r)) :=
  if (List.finRange r).all fun i => (f i).isRegularCheck κ X U then
    some (⟨fun i => ((f i).encloseFloat κ X U).inf 0,
      fun i => ((f i).encloseFloat κ X U).sup 0⟩ : Interval (Vec 𝕋 r)).materialise
  else none

/-- The boxes of the states `x(k)` and the outputs `y(k)` for `k < K`, from the box `X` of the
state at `k`. -/
@[step_of NonlinearSysDT.simulateDynExpr]
def NonlinearSysDT.step_runTrees [ToRat 𝕋] (κ : ℕ) (f : Fin n → DynExpr 𝕋)
    (g : Fin r → DynExpr 𝕋) (u : ℕ → Vec 𝕋 m) :
    ℕ → ℕ → Interval (Vec 𝕋 n) → Option (List (Interval (Vec 𝕋 n) × Interval (Vec 𝕋 r)))
  | 0, _, _ => some []
  | K + 1, k, X => do
    let y ← NonlinearSysDT.step_evalTrees κ g X (Interval.point (u k))
    -- the last time point has no step
    if K = 0 then pure [(X, y)]
    else
      let X' ← NonlinearSysDT.step_evalTrees κ f X (Interval.point (u k))
      let rest ← NonlinearSysDT.step_runTrees κ f g u K (k + 1) X'
      pure ((X, y) :: rest)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The states and outputs of the run `x(k+1) = f(x(k), u(k))`, `y(k) = g(x(k), u(k))` at `K` time
points, none if a tree is not certified on the boxes of the run. -/
def NonlinearSysDT.simulateDynExpr [ToRat 𝕋] (κ : ℕ) (f : Fin n → DynExpr 𝕋)
    (g : Fin r → DynExpr 𝕋) (x₀ : Vec 𝕋 n) (u : ℕ → Vec 𝕋 m) (K : ℕ) :
    Option (List (Interval (Vec 𝕋 n) × Interval (Vec 𝕋 r))) :=
  NonlinearSysDT.step_runTrees κ f g u K 0 (Interval.point x₀)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
