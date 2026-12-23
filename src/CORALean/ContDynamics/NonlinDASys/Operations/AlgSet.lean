module

public import CORALean.ContDynamics.NonlinDASys.Definitions.LoopStep
public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.ContSet.Zonotope.Float.Instances

@[expose] public section

/-!
# `AlgRelation.algSet`: the algebraic variables of a set of states

The image of the states under the stored affine map of the relation, and its box added:
`y✱ - S (R - x✱) + W`, a zonotope with the generators of `R`.

## Inputs
* `rel` – relation of the algebraic variables
* `R` – zonotope of the states

## Output
* the zonotope of the algebraic variables
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n p : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The algebraic variables of the states in `R` under the relation: `y✱ - S (R - x✱) + W`. -/
def NonlinDASys.AlgRelation.algSet (rel : NonlinDASys.AlgRelation 𝕋 n p)
    (R : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 p) :=
  ((Interval.point rel.ys).zonotope ⊞ Mtimes.mtimes (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) (-rel.S)
    (R ⊞ (Interval.point (-rel.xs)).zonotope).materialise) ⊞ rel.W.zonotope

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
