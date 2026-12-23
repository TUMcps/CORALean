module

public import CORALean.NN.Layers.Operations.SigmoidExtremumRelaxation
public import CORALean.NN.Layers.Operations.SigmoidSlope

@[expose] public section

/-!
# The sigmoid relaxation at the secant, with the error of the extremum

CORA's `poly_method = 'bounds'`: the line through the middle of the band around the secant, its
error that of the extremum of `σ t - m t` (`sigmoidExtremumRelaxation`). The slope is
`sigmoidSlope`, the secant clamped into the derivative's bracket, which costs nothing as a secant's
slope is a value of the derivative and keeps a narrow box from dividing noise by its width; on a
point it is the bracket's lower end. The error is widened by `w (1 + m max(|l|, |u|))`, the margin
of CORA.cpp's other lines.

## Inputs
* `k` – reduction depth of the exponential, also the steps of the root and the logarithm
* `w` – the margin's factor (CORA.cpp's `16 eps`)

## Output
* relaxation of the sigmoid with the secant's slope and the error of its extremum
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The clamped secant, the derivative's lower bound on a point. -/
@[step_of sigmoidSecantRelaxation]
def step_secantSlope (E : Enclosure 𝕋) (l u : 𝕋) : 𝕋 :=
  if ltStrict l u then sigmoidSlope E l u else sigmoidDerivLo E l u

/-- The margin `w (1 + |m| max(|l|, |u|))`, rounded up. -/
@[step_of sigmoidSecantRelaxation]
def step_secantMargin (w m l u : 𝕋) : 𝕋 :=
  mulUp (addUp one (mulUp (absolute m) (maximum (absolute l) (absolute u)))) w


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The relaxation of the extremum's error at the secant, the error widened by the margin. -/
def sigmoidSecantRelaxation (k : ℕ) (w : 𝕋) : Relaxation 𝕋 :=
  let R := sigmoidExtremumRelaxation k (step_secantSlope (sigmoidEnclosure k))
  { R with error := fun l u => addUp (R.error l u) (step_secantMargin w (R.slope l u) l u) }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
