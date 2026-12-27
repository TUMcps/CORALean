module

public import CORALean.Global.Float.Instances.Real.Instances
public import CORALean.NN.Layers.Definitions.LineJacobian
public import CORALean.NN.Layers.Definitions.Relaxation
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

/-!
# That six numbers are the derivatives of a line

Along every curve `(a, b)` of bounds through `(l, u)`, the slope, the offset and the error of the
line have the derivatives that the six numbers give by the chain rule. At `b` constant these are the
partial derivatives in `l`, at `a` constant those in `u`.

## Inputs
* `J` – the numbers
* `R` – the line
* `l` – the lower bound
* `u` – the upper bound

## Output
* the proposition that they are its derivatives
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

def LineJacobian.IsDerivativeOf (J : LineJacobian ℝ) (R : Relaxation ℝ) (l u : ℝ) : Prop :=
  ∀ (a b : ℝ → ℝ) (a' b' t : ℝ), a t = l → b t = u → HasDerivAt a a' t → HasDerivAt b b' t →
    HasDerivAt (fun s => R.slope (a s) (b s)) (J.slopeL * a' + J.slopeU * b') t ∧
    HasDerivAt (fun s => R.offset (a s) (b s)) (J.offsetL * a' + J.offsetU * b') t ∧
    HasDerivAt (fun s => R.error (a s) (b s)) (J.errorL * a' + J.errorU * b') t

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
