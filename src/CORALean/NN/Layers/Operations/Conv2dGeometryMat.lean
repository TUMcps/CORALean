module

public import CORALean.Global.Float.Interfaces
public import CORALean.NN.Layers.Operations.Conv2dGeometryTap

@[expose] public section

/-!
# The stencil matrix of a convolution

Every entry is a stored weight or zero, so nothing rounds.

## Inputs
* `n` – entries of the input
* `g` – geometry of the convolution
* `K` – kernel, a row of `g.taps` entries per output channel

## Output
* the matrix of the convolution
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The weight of the first tap reading the input, else zero. -/
def Conv2dGeometry.mat {n : ℕ} (g : Conv2dGeometry) (K : Fin g.outC → Fin g.taps → 𝕋) :
    Mat 𝕋 g.outDim n :=
  fun j i => Fin.foldr g.taps (fun l acc => if g.tap j.1 l.1 = some i.1 then
    (if h : j.1 / (g.Ho * g.Wo) < g.outC then K ⟨_, h⟩ l else zero) else acc) zero

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
