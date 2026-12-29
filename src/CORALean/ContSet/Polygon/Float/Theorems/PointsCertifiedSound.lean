module

public import CORALean.ContSet.Polygon.Float.Operations.PointsCertified
public import CORALean.ContSet.Polygon.Float.Theorems.ContainsPointSound

@[expose] public section

/-!
# The points given for a polygon lie in it

## Inputs
* `P` – the polygon
* `X` – the points

## Hypotheses
* none

## Conclusion
* every point that is given lies in the region of the polygon
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Polygon.pointsCertified_sound {P : Polygon 𝕋} {X : Array (Vec 𝕋 2)} : -- --- CONCL ---
    ∀ S ∈ P.pointsCertified X, ∀ x ∈ S, toRealVec x ∈ ContSetLike.toSet P := by -- --- PROOF ---
  intro S hS x hx
  simp only [Polygon.pointsCertified, Option.mem_def, Option.ite_none_right_eq_some,
    Option.some.injEq, Array.all_eq_true_iff_forall_mem] at hS
  obtain ⟨hall, rfl⟩ := hS
  exact Polygon.containsPoint_sound (hall x hx)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
