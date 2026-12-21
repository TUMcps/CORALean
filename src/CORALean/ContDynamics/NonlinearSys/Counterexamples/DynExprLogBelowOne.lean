module

public import CORALean.ContSet.Interval.Float.Operations.Log
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# `Interval.log`'s lower end is no bound below `1`

`logDownAlg` bisects `[0, a]` upwards from `0`, so for `0 < a < 1`, where `log a < 0`, it returns
a number above `log a`: at no bisection step it is `0` itself. `DynExpr.encloseFloat` took its `log`
from `Interval.log` and therefore did not enclose a logarithm of a number below `1` in a scalar
without its own `log`; it takes `logDownPos` now.

## Inputs
* none

## Hypotheses
* `hs` – the scalar has no `log` of its own

## Conclusion
* the lower end of `Interval.log` at the point `1/2` is above `log (1/2)`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.log_below_one_counterexample
    (hs : elemOverride (𝕋 := 𝕋) = none) : -- --- CONCL ---
    Real.log (1 / 2) < toReal ((Interval.log 0 0
      (Interval.point fun _ : Fin 1 => half (FloatOps.one : 𝕋))).inf 0) := by -- --- PROOF ---
  have h : (Interval.log 0 0 (Interval.point fun _ : Fin 1 => half (FloatOps.one : 𝕋))).inf 0
      = (FloatOps.zero : 𝕋) := by
    show logDown 0 0 (half (FloatOps.one : 𝕋)) = _
    unfold logDown
    rw [hs]
    rfl
  rw [h, toReal_zero]
  exact Real.log_neg (by norm_num) (by norm_num)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
