module

public import CORALean.ContSet.Conversion.Float.Instances
public import CORALean.ContSet.Conversion.Float.Operations.Basic
public import CORALean.ContSet.Conversion.Float.Operations.PolyZonotope_to_Interval
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Conversion.Real.Operations.Basic
public import CORALean.ContSet.Conversion.Real.Operations.PolyZonotope_to_Interval
public import CORALean.ContSet.Conversion.Real.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.NN.Layers.Definitions.Relaxation
public import CORALean.NN.Layers.Layer
public import CORALean.NN.Layers.Operations.RelaxationBox
public import CORALean.Global.StepOf

@[expose] public section

/-!
# Activation layers

CORA's `nnActivationLayer`: the same scalar function applied to every neuron, relaxed per
neuron by a `Relaxation` read at the neuron's own box. The slope is what distinguishes this from
interval arithmetic, and the relaxation is where all of a network's precision is decided.

The layer needs `IntervalOuter`, which the linear one does not, because the relaxation is a
function of the input bounds. It rounds in exactly one place, `Relaxation.box`; the slope
matrix is stored exactly and the propagation rounds inside `mtimes` and `plus`. `σ` appears
only in `Layer.activation_encloses`: the layer itself never sees it.

## Inputs
* `R` – relaxation of the activation

## Output
* layer applying the relaxation to every neuron
-/

-- Authors:       Claude Opus 5.5
-- Written:       02-September-2026
-- Last update:   23-September-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open ContSet ContSetLike Plus Mtimes Float.IntervalOuter Float.OfInterval

variable {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋]
  {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)] [∀ n, Plus (S n) (Vec ℝ n)]
  [Mtimes (Mat 𝕋) S] [Float.IntervalOuter S 𝕋] [Float.OfInterval S 𝕋] {n : ℕ}
open Float


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The affine map the relaxation chose, as a matrix, so that `mtimes` carries it. -/
@[step_of Layer.activation]
def Relaxation.step_slopeMat (R : Relaxation 𝕋) (I : Interval (Vec 𝕋 n)) : Mat 𝕋 n n :=
  diagonalBlock fun i => R.slope (I.inf i) (I.sup i)


-- =====================================  MAIN DEFINITION  ====================================== --

def Layer.activation (R : Relaxation 𝕋) : Layer S n n where
  enclose s :=
    -- the box and the slopes are stored: the product reads every slope once per generator
    let I := (interval s).materialise
    let M := (Interval.point (R.step_slopeMat I)).materialiseMat
    plus (mtimes M.inf s) (ofInterval (R.box I).materialise)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
