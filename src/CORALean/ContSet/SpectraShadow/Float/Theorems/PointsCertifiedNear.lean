module

public import CORALean.ContSet.SpectraShadow.Float.Operations.PointsCertified
public import CORALean.ContSet.SpectraShadow.Float.Theorems.ContainsCertifiedNear

@[expose] public section

/-!
# The points given for a spectrahedral shadow are near it

## Inputs
* `S` – spectrahedral shadow
* `H` – the linear rows of its inequality
* `V` – for each point the solver's proposals for the variables
* `P` – the points
* `reach` – how far a coordinate of a point may lie from the set

## Hypotheses
* none

## Conclusion
* for every point that is given, a point of the shadow that differs from it in no coordinate by more
  than `reach`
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

theorem SpectraShadow.pointsCertified_near {S : SpectraShadow 𝕋 (Vec 𝕋 n)} {H : HalfspaceRows 𝕋}
    {V : Array (List (Array 𝕋))} {P : Array (Vec 𝕋 n)} {reach : 𝕋} : -- --- CONCL ---
    ∀ R ∈ S.pointsCertified H V P reach, ∀ p ∈ R, ∃ x ∈ InflatedContSet.nominalSet S,
      ∀ i, |x i - toReal (p i)| ≤ toReal reach := by -- --- PROOF ---
  intro R hR p hp
  simp only [SpectraShadow.pointsCertified, Option.mem_def, Option.ite_none_right_eq_some,
    Option.some.injEq, List.all_eq_true, List.mem_range] at hR
  obtain ⟨hall, rfl⟩ := hR
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hp
  have := SpectraShadow.containsCertified_near (hall k hk)
  simpa only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
    using this

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
