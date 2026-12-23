module

public import CORALean.ContSet.ConZonotope.Float.Theorems.IntersectHPolytopeFactorsOuter

@[expose] public section

/-!
# No result of `ConZonotope.intersectHPolytopeFactors` proves the sets disjoint

A common point would give a result (`ConZonotope.intersectHPolytopeFactors_outer`).

## Inputs
* `cZ` – float constrained zonotope
* `P` – halfspace polytope

## Hypotheses
* `h` – no result is returned

## Conclusion
* the set and the polytope have no common point
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- No result: the two sets have no common point. -/
theorem ConZonotope.intersectHPolytopeFactors_none {cZ : ConZonotope 𝕋 (Vec 𝕋 n)}
    {P : HPolytope 𝕋 (Vec 𝕋 n)} (h : cZ.intersectHPolytopeFactors P = none) :
    Disjoint cZ.toSet P.toSet :=
  Set.disjoint_left.mpr fun _ hx hP => by
    obtain ⟨R, hR, -⟩ := cZ.intersectHPolytopeFactors_outer P hx hP
    rw [h] at hR
    cases hR

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
