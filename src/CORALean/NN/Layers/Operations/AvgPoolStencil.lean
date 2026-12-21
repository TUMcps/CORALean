module

public import CORALean.NN.Layers.Operations.LinearFolded
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The average pool the oracle runs

CORA's `nnAvgPool2DLayer`, with zero padding counted in the mean: a `Layer.linear` at the stencil
of the windows with weight `1 / area` rounded up, the rounding of that weight enclosed
(`Layer.linearFolded`).

## Inputs
* `area` – number of entries of the window
* `tap` – the input each output's window reads, `none` on a pad

## Output
* layer averaging each window
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open ContSet ContSetLike Plus Mtimes Float Float.FloatOps

variable {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋]
  {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)] [∀ n, Plus (S n) (Vec ℝ n)]
  [Mtimes (Mat 𝕋) S] [Float.IntervalOuter S 𝕋] [Float.OfInterval S 𝕋]
  [Float.AddError S 𝕋] {n m k c : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The matrix of a sliding window: output `j` reads the inputs its taps name, each at the weight
`w j`; a tap on a pad is `none` and reads nothing, and an input no tap names has weight zero. -/
@[step_of Layer.avgPoolStencil]
def Layer.step_stencilMat (tap : Fin m → Fin k → Option (Fin n)) (w : Fin m → 𝕋) : Mat 𝕋 m n :=
  fun j i => Fin.foldr k (fun l acc => if tap j l = some i then w j else acc) zero


-- =====================================  MAIN DEFINITION  ====================================== --

def Layer.avgPoolStencil (area : 𝕋) (tap : Fin m → Fin k → Option (Fin n)) : Layer S n m :=
  Layer.linearFolded (Layer.step_stencilMat tap fun _ => divUp one area) (fun _ => zero)
    ⟨Layer.step_stencilMat tap fun _ => divDown one area,
     Layer.step_stencilMat tap fun _ => divUp one area⟩ ⟨fun _ => zero, fun _ => zero⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
