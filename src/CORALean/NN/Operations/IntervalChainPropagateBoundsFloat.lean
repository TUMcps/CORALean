module

public import CORALean.NN.Operations.IntervalChainFwdFloat
public import CORALean.NN.Operations.IntervalChainOfReluLayersFloat
public import CORALean.NN.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.Point

@[expose] public section

/-!
# The bounds of the next ReLU layer

CORA's `propagateBounds`: from bounds `[l, u]` of the inputs of a ReLU layer, the bounds of the
inputs of the next one, by interval propagation of the ReLU's box image through the layers between
(`IntervalChain.fwd`), met with the bounds already known for it.

## Inputs
* `n` – width of the ReLU layer
* `L` – the layers after it, up to and including the next ReLU layer's linear map
* `l` – lower bounds of the ReLU layer's inputs
* `u` – upper bounds
* `known` – bounds already known of the next layer's inputs, if any

## Output
* lower and upper bounds
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def IntervalChain.propagateBounds (n : ℕ) (L : List (ReluLayer 𝕋)) (l u : Vec 𝕋 n)
    (known : Option (Vec 𝕋 (IntervalChain.ofReluLayers n L).1 ×
      Vec 𝕋 (IntervalChain.ofReluLayers n L).1)) :
    Vec 𝕋 (IntervalChain.ofReluLayers n L).1 × Vec 𝕋 (IntervalChain.ofReluLayers n L).1 :=
  -- the ReLU's image of the box, then the maps
  let start : IntervalChain 𝕋 n (IntervalChain.ofReluLayers n L).1 :=
    .act reluBoxEnclosure reluDerEnclosure (IntervalChain.ofReluLayers n L).2
  let P := start.fwd (Interval.point l, Interval.point u)
  match known with
  | none => (P.1.inf, P.2.sup)
  | some (sl, su) =>
    (fun i => maximum (P.1.inf i) (sl i), fun i => minimum (P.2.sup i) (su i))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
