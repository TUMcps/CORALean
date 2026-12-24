module

public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Operations.CrownNetSweep
public import CORALean.NN.Definitions.SetBasedNetAdamOptions
public import CORALean.NN.Layers.Operations.ClampUnit
public import CORALean.NN.Operations.SetBasedNetAdamSlopes

@[expose] public section

/-!
# The slopes of an ascent of CROWN's backward bound

CORA.cpp's `priv_backward_alpha` for one row and one box: Adam's steps on the bound's gradient. The
gradient of a crossing neuron's lower slope is its input at the corner of the box where the bound is
attained, times the positive part of its row entry (`CrownNet.sweep`). Only tuning: the chain at any
slopes gives a sound bound. That chain is the caller's: `CrownNet.withNode` for a chain of ReLUs,
`ActNet.record` for one with other activations, whose layers ignore the slopes.

## Inputs
* `make` – the chain at slopes per activation layer
* `start` – the slopes before the first step
* `Λ` – the row on the outputs
* `x` – the box's center
* `r` – the box's radius
* `o` – Adam's numbers
* `steps` – the number of steps
* `step` – Adam's step

## Output
* the slopes after each step, one entry per ReLU layer
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.alphaSlopes (make : List (Array 𝕋) → CrownNet 𝕋 n k) (start : List (Array 𝕋))
    (Λ : Vec 𝕋 k) (x r : Vec 𝕋 n) (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) :
    List (List (Array 𝕋)) :=
  ((List.range steps).foldl (fun (αs, s) t =>
    -- 1. the gradients of the slopes so far, at the corner of the box where the bound is attained
    let layers := ((make (s.map (·.1))).sweep Λ x r).2
    -- 2. Adam's step
    let s := SetBasedNet.adamSlopes o step clampUnit t s (layers.map (·.1))
    (αs ++ [s.map (·.1)], s))
    ([], start.map fun α => (α, #[], #[]))).1

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
