module

public import CORALean.ContSet.Taylm.Float.Operations.RangeTrig
public import CORALean.NN.Layers.Operations.ActivationNameRange

@[expose] public section

/-!
# The image of an interval under an activation

CORA.cpp's `priv_activation_box`, the step of CORA's interval bound propagation: an increasing
activation takes its values at the two ends, `reciprocal` falls, the square dips to zero where the
interval crosses it, and sine and cosine take the values at the ends or `-1` and `1` where a peak
may lie inside (`Taylm.rangeTrig`). At round to nearest each end is the machine's value.

## Inputs
* `k` – reduction depth of the elementary functions
* `p` – tuning of the sine and cosine at the ends
* `f` – name of the activation
* `l` – lower end
* `u` – upper end

## Output
* the image, `none` for an exponential above the bound of `ActivationName.range`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The image of `[l, u]` under the function of the name. -/
def ActivationName.image (k p : ℕ) (f : ActivationName) (l u : 𝕋) : Option (Interval 𝕋) :=
  match f with
  | .sin => some (Taylm.rangeTrig p false ⟨l, u⟩)
  | .cos => some (Taylm.rangeTrig p true ⟨l, u⟩)
  | .square => ActivationName.square.range k l u
  | .reciprocal => do
    let a ← ActivationName.reciprocal.range k u u
    let b ← ActivationName.reciprocal.range k l l
    pure ⟨a.inf, b.sup⟩
  -- the others increase
  | _ => do
    let a ← f.range k l l
    let b ← f.range k u u
    pure ⟨a.inf, b.sup⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
