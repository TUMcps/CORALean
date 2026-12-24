module

public import CORALean.NN.Definitions.SetBasedNetAdamOptions
public import CORALean.NN.Layers.Operations.ClampUnit
public import CORALean.NN.Operations.SetBasedNetAdamSlopes

@[expose] public section

/-!
# Slopes along an ascent

Adam's steps on a gradient that is the caller's, CORA.cpp's `priv_adam_slopes` in a loop. Only
tuning: a sound bound holds at any slopes.

## Inputs
* `gradient` – the gradient at slopes, one entry per layer
* `start` – the slopes before the first step
* `o` – Adam's numbers
* `steps` – the number of steps
* `step` – Adam's step

## Output
* the slopes after each step
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def SetBasedNet.slopeAscent (gradient : List (Array 𝕋) → List (Array 𝕋)) (start : List (Array 𝕋))
    (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) : List (List (Array 𝕋)) :=
  ((List.range steps).foldl (fun (αs, s) t =>
    -- the gradient at the slopes so far, and Adam's step
    let s := SetBasedNet.adamSlopes o step clampUnit t s (gradient (s.map (·.1)))
    (αs ++ [s.map (·.1)], s))
    ([], start.map fun α => (α, #[], #[]))).1

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
