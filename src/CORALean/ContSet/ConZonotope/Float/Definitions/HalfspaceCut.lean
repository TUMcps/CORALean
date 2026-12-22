module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# A cut of a box by a halfspace

What a pass of Fourier-Motzkin's bounds does with one row: from a box and the halfspace
`a ⬝ x ≤ b` a box. `KeepsHalfspace` is all that `ConZonotope.fourierMotzkinPass` needs of it.

## Inputs
* `𝕋` – the dtype
* `q` – the dimension

## Output
* the type of the cuts
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic


-- =====================================  MAIN DEFINITION  ====================================== --

/-- A contraction of a box by the halfspace `a ⬝ x ≤ b`. -/
abbrev ConZonotope.HalfspaceCut (𝕋 : Type) (q : ℕ) : Type :=
  Interval (Vec 𝕋 q) → Vec 𝕋 q → 𝕋 → Interval (Vec 𝕋 q)

/-- Whether the cut keeps every point of its box in its halfspace. -/
def ConZonotope.HalfspaceCut.KeepsHalfspace {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q : ℕ}
    (cut : ConZonotope.HalfspaceCut 𝕋 q) : Prop :=
  ∀ (B : Interval (Vec 𝕋 q)) (a : Vec 𝕋 q) (b : 𝕋) (x : Vec ℝ q), x ∈ B.toSet →
    ∑ j, toReal (a j) * x j ≤ toReal b → x ∈ (cut B a b).toSet

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
