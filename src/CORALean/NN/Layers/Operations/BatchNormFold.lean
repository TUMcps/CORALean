module

public import CORALean.NN.Layers.Operations.LinearFolded
public import CORALean.Global.Float.SqrtDownCora
public import CORALean.Global.Float.Sqrt

@[expose] public section

/-!
# Batch normalization from its unfolded weights

CORA's `nnBatchNormLayer` at inference, `x ↦ γ (x - μ) / √(σ² + ε) + β` per channel, folded as
CORA.cpp folds it: factor `γ / √(σ² + ε)` with the root rounded up and the quotient rounded up,
bias `β - μ factor`. The folding is rounded, so the exact factor and bias are bracketed (the root
from below by `sqrtDownCora`) and the gap enclosed (`Layer.linearFolded`). The layer is defined
where `√(σ² + ε)` from below is positive.

## Inputs
* `chan` – channel of each coordinate
* `p` – Newton steps of the roots, where the format has no root of its own
* `scale` – `γ` per channel
* `offset` – `β` per channel
* `mean` – `μ` per channel
* `var` – `σ²` per channel
* `eps` – `ε`

## Output
* layer normalizing each coordinate by its channel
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


-- =====================================  MAIN DEFINITION  ====================================== --

def Layer.batchNormFold (chan : Fin n → Fin c) (p : ℕ) (scale offset mean var : Vec 𝕋 c)
    (eps : 𝕋) : Layer S n n :=
  let factor : Vec 𝕋 c := fun i => divUp (scale i) (sqrtUp p (addUp (var i) eps))
  let bias : Vec 𝕋 c := fun i => subUp (offset i) (mulUp (mean i) (factor i))
  -- the exact factor `γ / r`, `r` between the two roots
  let rlo : Vec 𝕋 c := fun i => sqrtDownCora p (addDown (var i) eps)
  let rhi : Vec 𝕋 c := fun i => sqrtUp p (addUp (var i) eps)
  let flo : Vec 𝕋 c := fun i => minimum (divDown (scale i) (rlo i)) (divDown (scale i) (rhi i))
  let fhi : Vec 𝕋 c := fun i => maximum (divUp (scale i) (rlo i)) (divUp (scale i) (rhi i))
  Layer.linearFolded (diagonalBlock fun i => factor (chan i)) (fun i => bias (chan i))
    ⟨diagonalBlock fun i => flo (chan i), diagonalBlock fun i => fhi (chan i)⟩
    ⟨fun i => subDown (offset (chan i))
        (Float.Interval.mulHi (mean (chan i)) (mean (chan i)) (flo (chan i)) (fhi (chan i))),
     fun i => subUp (offset (chan i))
        (Float.Interval.mulLo (mean (chan i)) (mean (chan i)) (flo (chan i)) (fhi (chan i)))⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
