module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.Global.Float.FloatBound
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# The inner Minkowski difference of a box and a set known by its support

CORA's `minkDiff(I, S)` at a subtrahend that is no box: coordinate `i` of the difference is
bounded below by the support of `S` along `-e_i` added to `I.inf i`, above by `I.sup i` less the
support along `e_i`. A `FloatBound` carries its proof, so only true upper bounds of the support
can be handed in; both sums are rounded inward.

## Inputs
* `I` – the minuend box

## Hypotheses
* `up` – upper bounds of `x i` over the subtrahend
* `down` – upper bounds of `-x i` over the subtrahend

## Output
* the inner box of the difference
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ} {S : Set (Vec ℝ n)}


-- =====================================  MAIN DEFINITION  ====================================== --

def Interval.minkDiffSupport (I : Interval (Vec 𝕋 n))
    (up : ∀ i, FloatBound 𝕋 S (LinearMap.proj i))
    (down : ∀ i, FloatBound 𝕋 S (-LinearMap.proj i)) : Interval (Vec 𝕋 n) where
  inf := fun i => addUp (I.inf i) (down i).val
  sup := fun i => subDown (I.sup i) (up i).val

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
