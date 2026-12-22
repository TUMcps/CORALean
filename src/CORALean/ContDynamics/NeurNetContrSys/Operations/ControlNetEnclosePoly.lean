module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.ControlLayerPropagate
public import CORALean.ContSet.PolyZonotope.Float.Operations.DropZeroIndepFrom
public import CORALean.NN.Layers.Operations.PolyBoxIndep

@[expose] public section

/-!
# The enclosure of a controller on polynomial zonotopes

`ControlNet.enclose` with the box of every activation in the independent generators, CORA's
`evaluatePolyZonotope` of order 1 with `add_approx_error_to_GI`: the factors and exponents of the
set stay, its generators are mapped, and each activation appends its errors, those of a neuron
without error dropped (`ControlNet.enclosePoly_tracks`).

## Inputs
* `n` – number of states
* `m` – number of outputs
* `N` – controller
* `X` – set of states

## Output
* a polynomial zonotope holding the controller's outputs
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float
open scoped CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ControlNet.enclosePoly {n m : ℕ} (N : ControlNet 𝕋 n m) (X : PolyZonotope (Vec 𝕋 n)) :
    PolyZonotope (Vec 𝕋 m) :=
  letI : OfInterval 𝒫𝒵[𝕋] 𝕋 := OfInterval.polyIndep
  match N with
  | .nil => X
  | .cons L rest =>
    rest.enclosePoly (((L.propagate (S := 𝒫𝒵[𝕋])).enclose X).dropZeroIndepFrom X.q).materialise

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
