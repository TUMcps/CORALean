module

public import CORALean.NN.Definitions.SetBasedNetBounding
public import CORALean.NN.Operations.ReluLayerSidesEmpty
public import CORALean.NN.Operations.ZonotopeOfRadii

@[expose] public section

/-!
# A box without an input on its sides excludes every polytope

CORA.cpp's `priv_sides_empty` in the check of a batch: a box that remembers sides of split neurons
and has no input on them (`ReluLayer.sidesEmpty`) is verified, and its other children still cover
the box it came from. A box that is verified already, or remembers no side, stays as it is.

## Inputs
* `n` – the inputs
* `L` – the layers
* `gens` – the input dimensions with a generator
* `slots` – the neurons whose errors get a generator, one entry per ReLU layer
* `x` – the center of the box
* `r` – its radii
* `σ` – the sides that the box remembers
* `e` – per polytope whether the box excludes it

## Output
* the polytopes excluded: `e`, or all of them
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `e`, or every polytope where the box has no input on the sides `σ`. -/
def SetBasedNet.closeEmpty (n : ℕ) (L : List (ReluLayer 𝕋)) (gens : List (Fin n))
    (slots : List (GraphSlots 𝕋)) (x r : Vector 𝕋 n) (σ : List SetBasedNet.Side) (e : List Bool) :
    List Bool :=
  if !e.all id && ReluLayer.sidesEmpty n L slots (Zonotope.ofRadii gens x r) σ
  then e.map fun _ => true else e

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
