module

public import CORALean.Specification.SyntaxTree.Operations.BackpropagationFloat
public import CORALean.Specification.SyntaxTree.Operations.BuildFloat

@[expose] public section

/-!
# A box contracted to where an expression takes a value in a target

The range of the expression over the box `B` and the outcome of `backpropagation` for the target
met with that range: the contracted box, or that no point of the box takes a value in the target.

## Inputs
* `p` – tuning of the elementary functions
* `k` – tuning of `π` and of the Newton steps
* `steps` – Newton steps of the roots
* `s` – expression
* `B` – box of the variables
* `target` – interval of the wanted values

## Output
* range and outcome, none for an uncertified node
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The range over `B` and the backpropagation of `target`. -/
def SyntaxTree.contractFloat (p k steps : ℕ) (s : SyntaxTree.Shape 𝕋 n)
    (B : Float.Interval (Vec 𝕋 n)) (target : Float.SyntaxTree.Dom 𝕋) :
    Option (Float.SyntaxTree.Dom 𝕋 × SyntaxTree.Outcome (Float.Interval (Vec 𝕋 n))) :=
  (SyntaxTree.buildFloat p k steps B s).map fun t =>
    (t.value, SyntaxTree.backpropagationFloat t (Float.Interval.intersection target t.value) B)

variable {B : Float.Interval (Vec 𝕋 n)}

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
