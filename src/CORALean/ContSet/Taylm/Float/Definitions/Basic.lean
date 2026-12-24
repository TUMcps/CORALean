module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# `Float/Definitions`: small declarations

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --


namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ====================================  `Taylm.IsInRange`  ===================================== --
-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- A real number between the two ends of an interval of floats. -/
def Taylm.IsInRange (I : Interval 𝕋) (x : ℝ) : Prop := toReal I.inf ≤ x ∧ x ≤ toReal I.sup


end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
