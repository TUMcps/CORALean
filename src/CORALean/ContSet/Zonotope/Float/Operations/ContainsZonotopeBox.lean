module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# `Zonotope.containsZonotopeBox`: `Z₁ ⊆ Z₂` for a box `Z₂`, decided exactly

A zonotope whose generators lie along the axes is a box, flat where a row is zero. It holds another
one if in every row the shift of the centers and the radius of the inner set are at most its own
radius. The stored numbers are decoded to ℚ (`ToRat`) and compared there, so a set that touches the
boundary passes.

## Inputs
* `Z₂` – outer zonotope
* `Z₁` – inner zonotope

## Output
* true when the outer set is a box that holds the inner
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Row by row, `|c₁ - c₂| + ∑ |G₁| ≤ ∑ |G₂|` for a `Z₂` with generators along the axes. -/
def Zonotope.containsZonotopeBox (Z₂ Z₁ : Zonotope (Vec 𝕋 n)) : Bool :=
  let q : 𝕋 → ℚ := ToRat.toRat
  -- 1. every generator of the outer set is along one axis
  ((List.finRange Z₂.h).all fun k => (List.finRange n).all fun i => (List.finRange n).all fun j =>
      (i = j ∨ q (Z₂.G k i) = 0 ∨ q (Z₂.G k j) = 0 : Bool))
    -- 2. row by row, the center's shift and the inner radius are at most the outer radius
    && ((List.finRange n).all fun i =>
      (|q (Z₁.c i) - q (Z₂.c i)| + ∑ j, |q (Z₁.G j i)| ≤ ∑ k, |q (Z₂.G k i)| : Bool))
    -- 3. the error boxes nest
    && ((List.finRange n).all fun i =>
      (q (Z₂.I_error.inf i) ≤ q (Z₁.I_error.inf i)
        ∧ q (Z₁.I_error.sup i) ≤ q (Z₂.I_error.sup i) : Bool))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
