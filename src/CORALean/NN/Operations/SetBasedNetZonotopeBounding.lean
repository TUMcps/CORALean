module

public import CORALean.NN.Definitions.SetBasedNetBounding
public import CORALean.NN.Operations.SetBasedNetExcluded

@[expose] public section

/-!
# The bounding by the zonotope alone

CORA.cpp's `bounding_method` `"conzonotope"`: the check (8) of [1, Alg. 1] on the output zonotope's
lower bounds, and nothing more.

## Inputs
* `K` – the rows per polytope
* `margin` – what a row's lower bound must exceed
* `pc` – the case of each polytope

## Output
* the bounding: the lower bounds unchanged and the polytopes they exclude

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] {n P : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def SetBasedNet.zonotopeBounding (K : ℕ) (margin : 𝕋) (pc : Fin P → ℕ) :
    SetBasedNet.Bounding 𝕋 n :=
  fun sets => sets.map fun (_, _, c, lower, _) =>
    (lower, SetBasedNet.excluded K margin pc lower c, [])

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
