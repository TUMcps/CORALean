module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEvalEqOfWithin
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprSameFunctionWithin

@[expose] public section

/-!
# Expressions found to be the same function without a tolerance have the same value

What `DynExpr.IsWithin` says at zero.

## Inputs
* `t` – the tolerance
* `f` – the first expression
* `g` – the second expression
* `x` – state of the system
* `u` – input of the system

## Hypotheses
* `t_nonpos` – the tolerance is not positive
* `h` – the answer is `true`

## Conclusion
* their values at every point are equal
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.sameFunction_eval {t : ℚ} {f g : DynExpr 𝕋} (t_nonpos : t ≤ 0)
    (h : f.sameFunction n m t g = true) (x : Vec ℝ n) (u : Vec ℝ m) :
    f.eval x u = g.eval x u := by
  have hw := sameFunction_within h
  rw [max_eq_right (by exact_mod_cast t_nonpos)] at hw
  exact eval_eq_of_within hw x u

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
