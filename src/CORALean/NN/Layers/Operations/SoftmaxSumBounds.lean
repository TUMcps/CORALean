module

public import CORALean.NN.Layers.Operations.WidenedImage
public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.Global.Float.Exp
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The bounds of a softmax's sums of exponentials

CORA.cpp's `aux_box_image` for a layer that sums the outputs of an exp layer: the exponentials of
`[l, u]` lie in the box `[e^l, e^u]`, whose image under `x ↦ W x + b` is the center's image
`c = W m + b` plus or minus `r = |W| ρ`, `m` and `ρ` the box's middle and radius. CORA.cpp widens
`r` by `w (|W| |m| + |b| + r)` (`w = (n + 4) eps`); the rounding of the middle and of the center's
image is paid on top, a difference of one value rounded two ways that is zero at round to nearest,
where this is CORA.cpp's order.

## Inputs
* `k` – the exponential's reduction depth
* `w` – the margin's factor (CORA.cpp's `(n + 4) eps`)
* `W` – the sum layer's weights
* `b` – the sum layer's bias
* `l` – the lower bounds of the exponentials' arguments
* `u` – the upper bounds of the exponentials' arguments

## Output
* the box of the sums
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       23-November-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {m n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The center's image `W m + b`, minus and plus the half-width. -/
def softmaxSumBounds (k : ℕ) (w : 𝕋) (W : Mat 𝕋 m n) (b : Vec 𝕋 m) (l u : Vec 𝕋 n) :
    Interval (Vec 𝕋 m) :=
  widenedImage w W b (fun j => expDown k (l j)) fun j => expUp k (u j)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
