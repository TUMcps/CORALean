module

public import CORALean.NN.Theorems.InputNeuronOrderFloatOfMem
public import CORALean.NN.Operations.InputNeuronOrderFloat
public import CORALean.NN.Operations.InputNeuronOrder
public import CORALean.NN.Theorems.IntervalChainSensitivityFloatOuter

@[expose] public section

/-!
# A float ranking of the input neurons is the real one
If `IntervalChain.getInputNeuronOrder` returns a ranking for a float interval chain standing for a
smooth real one (`IntervalChain.Encloses`), the real `getInputNeuronOrder` of the chain of its
layers at every point of the input box is that ranking. `in-order` and `snake` are index lists, the
same in both. The sensitivity of the real chain lies in the float box (`sensitivity_outer`), so each
neuron's real key lies in its key box; strictly separated boxes decide every comparison of the
stable sort as the real keys do, and a sort whose comparisons agree on its elements returns the
same list.

## Inputs
* `c` – float interval chain
* `r` – real interval chain
* `method` – ranking method
* `X` – box of input points
* `x` – real input point
* `inputSize` – image size, if given

## Hypotheses
* `hc` – the float chain stands for the real chain
* `hs` – the real chain's activations have the stored derivatives
* `hx` – the point lies in the box

## Conclusion
* a ranking the float chain returns is the real ranking
-/

-- Authors:       Claude Sonnet 5.5, Claude Sonnet 5.6
-- Written:       26-October-2026
-- Last update:   28-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- With smooth activations the backpropagated sensitivity is the derivative of the chain. -/
theorem IntervalChain.getInputNeuronOrder_eq {c : IntervalChain 𝕋 n m}
    {r : Real.IntervalChain n m} (hc : c.Encloses r) (hs : r.IsSmooth) (method : InputOrderMethod)
    (X : Interval (Vec 𝕋 n)) {x : Vec ℝ n} (hx : x ∈ X.toSet)
    (inputSize : Option (ℕ × ℕ × ℕ)) : -- --- CONCL ---
    ∀ L ∈ c.getInputNeuronOrder method X inputSize,
      CORALean.getInputNeuronOrder r.toChain method x inputSize = L := by -- --- PROOF ---
  exact IntervalChain.getInputNeuronOrder_of_mem method X
    (IntervalChain.sensitivity_outer hc hs X x hx) inputSize

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
