module

public import CORALean.ContSet.ConPolyZono.Float.Operations.MinkDiff

@[expose] public section

/-!
# `ConPolyZono.minkDiffV`: a constrained polynomial zonotope minus a hull of points

CORA's `@conPolyZono/minkDiff` for a polytope, constrained zonotope or zonotope bundle subtrahend,
which it replaces by its vertices [1, Lemma 1]: the minuend made `dependent`, moved by `-v₁`, then
cut with the minuend moved by `-vᵢ` for every further vertex. CORA calls the result exact, which
it is for a convex minuend only; here it is an enclosure of the difference.

## Inputs
* `cPZ` – minuend
* `V` – the vertices of the subtrahend, at least one

## Output
* enclosure of the Minkowski difference

## References

* [1] [M. Althoff. "On Computing the Minkowski Difference of Zonotopes". arXiv preprint
      arXiv:1512.02794,
      2015.](../../../../../../references/2015/althoff-arxiv-minkowski-difference.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `cPZ ⊖ conv V`: the intersection of the minuend moved by every `-vᵢ`. -/
def ConPolyZono.minkDiffV (cPZ : ConPolyZono 𝕋 (Vec 𝕋 n)) (V : Fin (k + 1) → Vec 𝕋 n) :
    ConPolyZono 𝕋 (Vec 𝕋 n) :=
  -- the independent generators become dependent ones
  let P := cPZ.dependent
  -- the minuend moved by `-v`
  let moved : Vec 𝕋 n → ConPolyZono 𝕋 (Vec 𝕋 n) := fun v =>
    P.plus (Zonotope.point (-v)).conPolyZono
  -- cut with one translate per further vertex
  Fin.foldl k (fun R i => R.intersection (moved (V i.succ))) (moved (V 0))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
