module

public import Mathlib.Init

@[expose] public section

/-!
# The derivatives of an activation's line in its bounds

The line of an activation on `[l, u]` is a slope, an offset and an error (`Relaxation`). The
derivatives of the three in `l` and in `u` are what the reverse pass through the line needs
(CORA.cpp's `LineJacobian`).
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- The derivatives of a line's slope, offset and error in the lower and in the upper bound. -/
structure LineJacobian (S : Type) where
  /-- The slope's in `l`. -/
  slopeL : S
  /-- The slope's in `u`. -/
  slopeU : S
  /-- The offset's in `l`. -/
  offsetL : S
  /-- The offset's in `u`. -/
  offsetU : S
  /-- The error's in `l`. -/
  errorL : S
  /-- The error's in `u`. -/
  errorU : S

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
