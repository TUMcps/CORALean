module

public import CORALean.NN.Definitions.WeightLayerFloat
public import CORALean.NN.Definitions.WeightLayer
public import CORALean.NN.Definitions.Basic

@[expose] public section

/-!
# A float layer stands for a real one
`WeightLayer.Encloses R L L'`: the two layers are of one kind, the real weights lie in the float
boxes, and `R` relates the stored enclosure of an activation to the real function: `EnclosesScalar`
for a network that is evaluated, nothing for one whose activations are only carried along.

## Inputs
* `R` – relation between an activation's enclosure and the real function

## Output
* the statement that the float one encloses the real one
-/

-- Authors:       Claude Sonnet 5.5, Claude Sonnet 5.6
-- Written:       26-October-2026
-- Last update:   28-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The real layer is of the float layer's kind, with its weights in the float boxes and its
functions related by `R`. -/
def WeightLayer.Encloses (R : (Interval 𝕋 → Interval 𝕋) → (ℝ → ℝ) → Prop) :
    ∀ {n m : ℕ}, WeightLayer 𝕋 n m → CORALean.WeightLayer ℝ n m → Prop
  | _, _, .linear W b, .linear W' b' => W' ∈ W.toSet ∧ b' ∈ b.toSet
  | _, _, .elementwiseAffine s o, .elementwiseAffine s' o' => s' ∈ s.toSet ∧ o' ∈ o.toSet
  | _, _, .identity, .identity => True
  | _, _, .activation fE, .activation f => R fE f
  | _, _, _, _ => False

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
