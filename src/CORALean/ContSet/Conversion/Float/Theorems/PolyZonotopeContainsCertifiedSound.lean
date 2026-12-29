module

public import CORALean.ContSet.Conversion.Float.Operations.Basic
public import CORALean.ContSet.ConPolyZono.Float.Theorems.ContainsCertifiedSound
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemNominalSet

@[expose] public section

/-!
# A point with proved factors is in the polynomial zonotope

The set without a constraint holds the same points.

## Inputs
* `pZ` – polynomial zonotope
* `y` – point
* `hints` – candidates

## Hypotheses
* `h` – one of them is certified

## Conclusion
* the point is in the set
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.containsCertified_sound {pZ : PolyZonotope (Vec 𝕋 n)} {y : Vec 𝕋 n}
    {hints : List (Array ℚ × Array ℕ × Array (Array ℚ))}
    (h : pZ.containsCertified y hints = true) : toRealVec y ∈ InflatedContSet.nominalSet pZ := by
  obtain ⟨a, β, ha, hβ, -, hy⟩ :=
    ConPolyZono.mem_nominalSet_iff.mp (ConPolyZono.containsCertified_sound h)
  exact PolyZonotope.mem_nominalSet_iff.mpr ⟨a, β, ha, hβ, hy⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
