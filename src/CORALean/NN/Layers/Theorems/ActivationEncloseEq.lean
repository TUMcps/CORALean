module

public import CORALean.NN.Layers.Operations.Activation

@[expose] public section

/-!
# What an activation layer computes, without the stores

`Layer.activation` stores the box of its input and the matrix of its slopes, since the product
reads every slope once per generator. Both stores are the identity: the layer is the image under
the slopes plus the relaxation's box, which is the form its proofs read.

## Inputs
* `R` – relaxation of the activation
* `s` – input set

## Hypotheses
* none

## Conclusion
* the layer's output is `mtimes` of the slope matrix plus the set of the relaxation's box
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open ContSet ContSetLike Plus Mtimes Float.IntervalOuter Float.OfInterval

variable {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋]
  {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)] [∀ n, Plus (S n) (Vec ℝ n)]
  [Mtimes (Mat 𝕋) S] [Float.IntervalOuter S 𝕋] [Float.OfInterval S 𝕋] {n : ℕ}
open Float


-- =======================================  MAIN THEOREM  ======================================= --

theorem Layer.activation_enclose_eq (R : Relaxation 𝕋) (s : S n) :
    (Layer.activation (S := S) (n := n) R).enclose s
      = plus (mtimes (R.step_slopeMat (interval s)) s)
          (ofInterval (R.box (interval s))) := by
  simp only [Layer.activation, Float.Interval.materialise_eq, Float.Interval.materialiseMat_eq]
  rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
