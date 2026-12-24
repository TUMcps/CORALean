module

public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Operations.CrownNetWithNode
public import CORALean.NN.Operations.CrownNetSweep
public import CORALean.NN.Operations.CrownNetStartSlopes
public import CORALean.NN.Definitions.SetBasedNetAdamOptions
public import CORALean.NN.Layers.Operations.ClampUnit
public import CORALean.NN.Operations.SetBasedNetAdamSlopes
public import CORALean.NN.Operations.CrownBackwardBoundFloat

@[expose] public section

/-!
# The best of CROWN's bounds over an ascent of the slopes

CORA.cpp's `priv_backward_alpha`: the backward bound of the chain at CROWN's slopes, then per step
the gradients of the slopes at the corner of the box that attains the bound (`CrownNet.sweep`), a
step of Adam, and the bound there; the largest of all. The chain at given slopes is the caller's:
`CrownNet.withNode` for a chain of ReLUs, `ActNet.record` for one with other activations, whose
layers ignore the slopes.

## Inputs
* `make` – the chain at slopes per activation layer, none for CROWN's
* `start` – the slopes before the first step
* `Λ` – the row on the outputs
* `x` – the box's center
* `r` – the box's radius
* `o` – Adam's numbers
* `steps` – the steps of the ascent
* `step` – Adam's step

## Output
* the best lower bound of `Λ y` over the box
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.bestBound (make : List (Array 𝕋) → CrownNet 𝕋 n k) (start : List (Array 𝕋))
    (Λ : Vec 𝕋 k) (x r : Vec 𝕋 n) (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) : 𝕋 :=
  ((List.range steps).foldl (fun (best, s) t =>
    -- 1. the gradients of the slopes so far, at the corner of the box where the bound is attained
    let layers := ((make (s.map (·.1))).sweep Λ x r).2
    -- 2. Adam's step, and the bound at the new slopes
    let s := SetBasedNet.adamSlopes o step clampUnit t s (layers.map (·.1))
    (maximum best ((make (s.map (·.1))).backwardBound Λ x r), s))
    ((make []).backwardBound Λ x r, start.map fun α => (α, #[], #[]))).1

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
