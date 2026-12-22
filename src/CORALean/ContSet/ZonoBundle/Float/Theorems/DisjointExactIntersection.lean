module

public import CORALean.ContSet.ZonoBundle.Float.Theorems.DisjointExactSound
public import CORALean.ContSet.ZonoBundle.Float.Theorems.IntersectionExact

@[expose] public section

/-!
# `ZonoBundle.disjointExact` of an intersection: the two bundles share no point

The intersection of two bundles lists the members of both, and its set is the intersection of the
sets (`intersection_exact`). So where the check finds it empty (`disjointExact_sound`), the two
bundles are disjoint.

## Inputs
* `zB₁` – first bundle
* `zB₂` – second bundle

## Hypotheses
* `h` – the check answers `true` on the intersection

## Conclusion
* the two bundles share no point
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- Two bundles whose intersection the check finds empty share no point. -/
theorem ZonoBundle.disjointExact_intersection {zB₁ zB₂ : ZonoBundle (Vec 𝕋 n)}
    (h : (zB₁.intersection zB₂).disjointExact = true) :
    Disjoint (zB₁.toSet : Set (Vec ℝ n)) zB₂.toSet := by
  rw [Set.disjoint_iff_inter_eq_empty, ← ZonoBundle.intersection_exact]
  exact ZonoBundle.disjointExact_sound h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
