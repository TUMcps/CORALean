module

public import CORALean.ContSet.HPolytope.Float.HPolytope
public import CORALean.Specification.Specification

@[expose] public section

/-!
# A specification of a closed loop and its time window

CORA.cpp's `TimedSpecification`: a safe set, an unsafe set or an invariant, a halfspace polytope,
and the times it speaks of, all of them where there are none.
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- A specification `spec` that holds at the times of `window`, at every time without one. -/
structure NeurNetContrSys.VerifySpec (𝕋 : Type) (n : ℕ) where
  window : Option (ℚ × ℚ)
  spec : Specification (HPolytope 𝕋 (Vec 𝕋 n))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
