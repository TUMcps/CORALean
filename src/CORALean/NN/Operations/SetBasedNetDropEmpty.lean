module

public import CORALean.NN.Definitions.SetBasedNetBounding
public import CORALean.NN.Operations.ReluLayerSidesEmpty
public import CORALean.NN.Operations.ZonotopeOfRadii

@[expose] public section

/-!
# A bounding that drops the boxes without an input on their sides

A box of the queue that remembers sides of split neurons and has no input on them
(`ReluLayer.sidesEmpty`) excludes every polytope: the check verifies it, and its other children
still cover the box it came from. Without this the search halves such a box until its radii are
zero. A box that the bounding `B` verifies, or that remembers no side, is as `B` leaves it.

## Inputs
* `n` – the inputs
* `L` – the layers
* `gens` – the input dimensions with a generator
* `slots` – the neurons whose errors get a generator, one entry per ReLU layer
* `B` – the bounding

## Output
* the bounding: `B`'s bounds, and `B`'s excluded polytopes or all of them
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       23-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def SetBasedNet.dropEmpty (n : ℕ) (L : List (ReluLayer 𝕋)) (gens : List (Fin n))
    (slots : List (GraphSlots 𝕋)) (B : SetBasedNet.Bounding 𝕋 n) : SetBasedNet.Bounding 𝕋 n :=
  fun sets => List.zipWith (fun (x, r, _, _, σ) (lower, e, steps) =>
    if !e.all id && ReluLayer.sidesEmpty n L slots (Zonotope.ofRadii gens x r) σ
    then (lower, e.map fun _ => true, steps) else (lower, e, steps)) sets (B sets)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
