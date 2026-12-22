module

public import CORALean.ContSet.PolyZonotope.Float.Definitions.Tracks
public import CORALean.ContSet.PolyZonotope.Float.Instances
public import CORALean.NN.Layers.Layer

@[expose] public section

/-!
# A layer that keeps the generators of a polynomial zonotope in front

`Layer.Tracks` on polynomial zonotopes: the image of every set keeps its factors and dependent
generators, each mapped, and its independent generators in front of those the layer adds
(`PolyZonotope.Tracks`). It is what the closed loop asks of a network to share the dependence of the
output on the state, which `Layer.Encloses` does not say.

## Inputs
* `L` – layer
* `f` – function

## Output
* proposition that the layer tracks the function on polynomial zonotopes
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float
open scoped CORALean.Float

variable {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Layer.TracksPoly (L : Layer 𝒫𝒵[𝕋] n m) (f : Vec ℝ n → Vec ℝ m) : Prop :=
  ∀ X : PolyZonotope (Vec 𝕋 n), X.Tracks (L.enclose X) f

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
