module

public import CORALean.NN.Layers.Operations.SigmoidSecantRelaxation
public import CORALean.NN.Layers.Operations.RelaxationOfAffineConj
public import CORALean.NN.Layers.Operations.DoubleRounding

@[expose] public section

/-!
# The tanh relaxation at the secant, with the error of the extremum

CORA's `poly_method = 'bounds'` of a tanh layer: `sigmoidSecantRelaxation` through
`tanh t = 2 σ(2 t) - 1`, at the doubled box. The secant of the sigmoid there is a quarter of the
tanh's, and the stationary points `±artanh √(1 - m)` are half the sigmoid's.

## Inputs
* `k` – reduction depth of the exponential
* `w` – the margin's factor (CORA.cpp's `16 eps`)

## Output
* relaxation of the tanh with the secant's slope and the error of its extremum
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `sigmoidSecantRelaxation` read through `tanh_eq_sigmoid`: `a = b = 2`, `c = -1`. -/
def tanhSecantRelaxation (k : ℕ) (w : 𝕋) : Relaxation 𝕋 :=
  Relaxation.ofAffineConj (sigmoidSecantRelaxation k w) doubleRounding doubleRounding (neg one)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
