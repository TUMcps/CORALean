module

public import CORALean.NN.Operations.ReluLayerHold
public import CORALean.NN.Operations.ReluLayerSideRow

@[expose] public section

/-!
# `ReluLayer.sidesEmpty`: whether no input of a set is on its sides

After an input split a box can lie wholly on the other side of a neuron whose side it remembers: it
holds `v ≥ 0` and the neuron's input is below zero on all of it, or the mirror case. Then the box
has no input on its sides (`ReluLayer.sidesEmpty_sound`). The row `a β ≤ e` of the side
(`ReluLayer.sideRow`) decides it: no factors in `[-1, 1]` meet it where `e + ∑ⱼ |aⱼ| < 0`, which for
`v ≥ 0` is the upper bound of the neuron's input, for `v ≤ 0` its lower bound negated. The row is
taken on the chain held on the sides of the other neurons, as a held neuron's own row says nothing;
a side changes only its own neuron and the layers after it, so these are the bounds that the pass
with every side held records.

## Inputs
* `n` – the inputs
* `L` – the layers
* `s` – the neurons whose errors get a generator, one entry per ReLU layer
* `Z` – the input set
* `σ` – the sides

## Output
* whether a side is certainly empty on the set
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether no factors in `[-1, 1]` meet the row `a β ≤ e`: `e + ∑ⱼ |aⱼ| < 0`, rounded up. -/
@[step_of ReluLayer.sidesEmpty]
def ReluLayer.step_rowEmpty (R : Array 𝕋 × 𝕋) : Bool :=
  ltStrict (addUp R.2 (sumUp fun g : Fin R.1.size => absolute R.1[g])) zero


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluLayer.sidesEmpty (n : ℕ) (L : List (ReluLayer 𝕋)) (s : List (GraphSlots 𝕋))
    (Z : Zonotope (Vec 𝕋 n)) (σ : List SetBasedNet.Side) : Bool :=
  σ.any fun a =>
    let others := σ.filter fun b => b.1 ≠ a.1 ∨ b.2.1 ≠ a.2.1
    ReluLayer.step_rowEmpty (ReluLayer.sideRow n (ReluLayer.hold L others) s Z a)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
