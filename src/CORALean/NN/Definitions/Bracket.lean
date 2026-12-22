module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# A number between two floats

Two floats around a real number. The arithmetic of `Operations/Basic` keeps the result between its
floats. At round-to-nearest both ends are the float that the same expression gives there, so an
algorithm written with it is the float algorithm, and at a sound dtype its rounding is accounted
for.
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ========================================  MAIN TYPE  ========================================= --

/-- Two floats, the bounds of a real number. -/
structure Bracket (𝕋 : Type) where
  lo : 𝕋
  hi : 𝕋

/-- The real number lies between the floats. -/
def Bracket.Holds (I : Bracket 𝕋) (v : ℝ) : Prop := toReal I.lo ≤ v ∧ v ≤ toReal I.hi

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
