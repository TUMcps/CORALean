module

public import CORALean.ContSet.Zonotope.Float.Operations.AbsorbRoundingIfAny
public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.Zonotope.Float.Operations.TensorHDown
public import CORALean.ContSet.Zonotope.Float.Operations.TensorHUp
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `Zonotope.tensorMultiplication`, over a floating-point scalar

CORA's `@zonotope/tensorMultiplication.m` for a third-order tensor `M = {M₁, ..., Mₙ}`: an
enclosure of `{ Mᵢⱼₖₗ xⱼ xₖ xₗ | x ∈ Z }` by a zonotope `(0, H)`, when the center of `Z` is the
origin (otherwise CORA leaves `H` undefined and errors). An error box of `Z` that is not zero is
made into `n` generators first (`absorbRoundingIfAny`), and the lists `options.list` count these
too; the generators of `H` are stored rounded down and the gap to rounding up is charged to the
box. CORA's `options.list.perm`, `.comb` and `.map` are arguments, as in the exact layer
(`Real.Zonotope.TensorLists`), and the second-order branch, which errors for every input, is not
modelled.

## Inputs
* `Z` – zonotope
* `M` – third-order tensor
* `L` – permutation lists

## Output
* zonotope enclosing the cubic tensor image
-/

-- Authors:       Claude Opus 5.5
-- Written:       12-October-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

@[step_of Zonotope.tensorMultiplication]
def Zonotope.step_tensorHDiff (M : Tensor3 𝕋 n) (Z : Zonotope (Vec 𝕋 n))
    (L : Real.Zonotope.TensorLists Z.h) : Fin n → Fin L.C → 𝕋 :=
  fun iDim cInd => subUp (Zonotope.tensorHUp M Z L iDim cInd) (Zonotope.tensorHDown M Z L iDim cInd)


-- =====================================  MAIN DEFINITION  ====================================== --

def Zonotope.tensorMultiplication (Z : Zonotope (Vec 𝕋 n)) (M : Tensor3 𝕋 n)
    (L : Real.Zonotope.TensorLists Z.absorbRoundingIfAny.h) : Zonotope (Vec 𝕋 n) where
  h := L.C
  c := fun _ => zero
  G := fun cInd iDim => Zonotope.tensorHDown M Z.absorbRoundingIfAny L iDim cInd
  I_error := Zonotope.generatorError (Zonotope.step_tensorHDiff M Z.absorbRoundingIfAny L)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
