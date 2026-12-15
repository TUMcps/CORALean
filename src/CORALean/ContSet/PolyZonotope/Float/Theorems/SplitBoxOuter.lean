module

public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeHalfWidthContains
public import CORALean.ContSet.Conversion.Float.Theorems.PolyZonotopeZonotopeFoldContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopePolyZonotopeContains
public import CORALean.ContSet.PolyZonotope.Float.Operations.SplitBox
public import CORALean.ContSet.PolyZonotope.Float.Theorems.ConstructOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.SplitOuter

@[expose] public section

/-!
# `PolyZonotope.splitBox` covers the set: `splitBox_outer`

The set lies in its zonotope enclosure, that in its box, the box in the zonotope of its midpoint
and half-widths, which lies in the union of its two halves; each half lies in its polynomial
zonotope and that in the constructor's result.

## Inputs
* `order` – column order of CORA's constructor
* `pZ` – polynomial zonotope
* `dim` – coordinate to cut

## Hypotheses
* none

## Conclusion
* every point of `pZ` lies in one of the two halves
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- `pZ ⊆ splitBox₁ ∪ splitBox₂`. -/
theorem PolyZonotope.splitBox_outer (order : ℕ → Array (Array ℕ) → Array ℕ)
    (pZ : PolyZonotope (Vec 𝕋 n)) (dim : Fin n) : -- --- CONCL ---
    pZ.toSet ⊆
      (pZ.splitBox order dim).1.toSet ∪ (pZ.splitBox order dim).2.toSet := by -- --- PROOF ---
  intro x hx
  -- the set, its zonotope, its box, the box's zonotope
  have hB := Interval.zonotopeHalfWidth_contains _
    (Zonotope.interval_contains _ (PolyZonotope.zonotopeFold_contains pZ hx))
  -- one of the two halves, then its polynomial zonotope and the constructor
  rcases Zonotope.split_outer _ dim hB with h | h
  · exact Or.inl (PolyZonotope.construct_outer _ order (Zonotope.polyZonotope_contains _ h))
  · exact Or.inr (PolyZonotope.construct_outer _ order (Zonotope.polyZonotope_contains _ h))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
