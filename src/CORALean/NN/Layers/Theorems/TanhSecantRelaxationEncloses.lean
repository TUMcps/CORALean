module

public import CORALean.NN.Layers.Operations.TanhSecantRelaxation
public import CORALean.NN.Layers.Theorems.SigmoidSecantRelaxationEncloses
public import CORALean.NN.Layers.Theorems.OfAffineConjEncloses
public import CORALean.NN.Layers.Theorems.Basic
public import CORALean.NN.Layers.Theorems.Real.TanhEqSigmoid

@[expose] public section

/-!
# The tanh relaxation at the secant is sound

The sigmoid relaxation's soundness, transported along `tanh t = 2 σ(2 t) - 1`.

## Inputs
* `k` – reduction depth of the exponential
* `w` – the margin's factor

## Hypotheses
* `hw` – the factor is not negative

## Conclusion
* the relaxation is sound for the tanh
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem tanhSecantRelaxation_encloses (k : ℕ) {w : 𝕋} (hw : 0 ≤ toReal w) :
    (tanhSecantRelaxation k w).Encloses Real.tanh :=
  Relaxation.ofAffineConj_encloses (sigmoidSecantRelaxation_encloses k hw)
    doubleRounding_encloses doubleRounding_encloses (by norm_num) (by norm_num)
    (fun t => by rw [toReal_neg, toReal_one, Real.tanh_eq_sigmoid]; ring)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
