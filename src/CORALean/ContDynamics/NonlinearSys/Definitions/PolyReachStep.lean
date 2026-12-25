module

public import CORALean.ContSet.PolyZonotope.Float.PolyZonotope

@[expose] public section

/-!
# `NonlinearSys.PolyReachStep`, one step of a polynomial-zonotope reach

The sets that a step of `linReachPolyLoopFloat` computes, what `post`'s reduction kept of their
dependent generators, and the sets the step leaves: the reduced ones, or the computed ones where
the step does not reduce.
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable (𝕋 : Type) [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] (n : ℕ)


-- ========================================  MAIN TYPE  ========================================= --

/-- One step: the computed sets and the error, the indices of the kept dependent generators of the
two sets where they are reduced, and the sets over the step and at its end. -/
structure NonlinearSys.PolyReachStep where
  full : PolyZonotope (Vec 𝕋 n) × PolyZonotope (Vec 𝕋 n) × Vec 𝕋 n
  kept : Option (List ℕ × List ℕ)
  Rτ : PolyZonotope (Vec 𝕋 n)
  R : PolyZonotope (Vec 𝕋 n)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
