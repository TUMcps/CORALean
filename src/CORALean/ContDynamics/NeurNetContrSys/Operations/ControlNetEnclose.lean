module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.ControlLayerPropagate

@[expose] public section

/-!
# The enclosure of a controller

The layers of a `ControlNet` as set propagations, one after the other: the linear map and the line
of each activation at its rule. `ControlLayer.propagate` is one layer.

## Inputs
* `n` – number of states
* `m` – number of outputs
* `N` – controller
* `X` – set of states

## Output
* a set holding the controller's outputs
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open ContSet

variable {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋]
  {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)] [∀ n, Plus (S n) (Vec ℝ n)]
  [Mtimes (Mat 𝕋) S] [Float.IntervalOuter S 𝕋] [Float.OfInterval S 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ControlNet.enclose {n m : ℕ} (N : ControlNet 𝕋 n m) (X : S n) : S m :=
  match N with
  | .nil => X
  | .cons L rest => rest.enclose ((L.propagate (S := S)).enclose X)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
