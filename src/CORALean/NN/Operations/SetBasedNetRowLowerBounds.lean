module

public import CORALean.NN.Operations.Basic
public import CORALean.ContSet.Zonotope.Float.Operations.Basic

@[expose] public section

/-!
# The lower bounds of the rows of polytopes over a zonotope

The left side of [1, Eq. 8] for every row of every polytope: CORA.cpp's `aux_margins`.

## Inputs
* `A` – rows of the polytopes, `P` of `K` rows
* `b` – offsets of the rows
* `Y` – the zonotope

## Output
* the lower bounds of `A_p,r y - b_p,r`, at place `p K + r`

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {k P K : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The lower bound `A_k c - Σ_g |A_k G_g| - b_k - Σ_j |A_kj| ρ_j` of every row over `Y`, its error
box's radii `ρ`, polytope by polytope, rounded down. -/
def SetBasedNet.rowLowerBounds (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K)
    (Y : Zonotope (Vec 𝕋 k)) : Array 𝕋 :=
  ((List.finRange P).flatMap fun p => (List.finRange K).map fun r =>
    -- `|A_k G_g|` bounded through both roundings of the product
    let gens := sumUp fun g : Fin Y.h =>
      maximum (absolute (dotUp (Y.G g) (A p r))) (absolute (dotDown (Y.G g) (A p r)))
    subDown (subDown (subDown (dotDown Y.c (A p r)) gens) (b p r))
      (SetBasedNet.errorBound Y.I_error (A p r))).toArray

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
