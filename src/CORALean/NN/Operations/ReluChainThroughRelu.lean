module

public import CORALean.NN.Operations.Basic
public import CORALean.NN.Operations.ReluLineAtSlope
public import CORALean.Global.Tensor

@[expose] public section

/-!
# A zonotope through a ReLU layer

Each neuron goes through its line (`ReluLine.atSlope`): the center and the generators are scaled by
the slope, the center moves by `h / 2`, and each neuron that is not carried on adds the generator
`h / 2` of its error.

## Inputs
* `n` – the neurons
* `q` – the generators
* `pass` – the neurons that are carried on
* `a` – the slopes of the neurons that cross zero
* `c` – the center
* `G` – the generators

## Output
* the center and the generators after the layer, the errors' last
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

noncomputable def ReluChain.throughRelu {n q : ℕ} (pass : Fin n → Bool) (a : ℕ → ℝ) (c : Vec ℝ n)
    (G : Fin q → Vec ℝ n) :
    Vec ℝ n × (Fin (q + (ReluChain.errors pass).length) → Vec ℝ n) :=
  let L i := ReluLine.atSlope (pass i) (a i) (c i) fun j => G j i
  (fun i => (L i).slope * c i + (L i).gap / 2,
    Fin.append (fun j i => (L i).slope * G j i)
      fun t i => if (ReluChain.errors pass).get t = i then (L i).gap / 2 else 0)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
