module

public import CORALean.ContSet.PolyZonotope.Float.Definitions.ContainsAt
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemToSetIffFiber

@[expose] public section

/-!
# The points of a polynomial zonotope are those at some factor values

A point of `pZ` is its point at some values of the factors in the unit box, and conversely
(`mem_toSet_iff_fiber`, with the independent factors named).

## Inputs
* `pZ` – polynomial zonotope
* `x` – point

## Hypotheses
* none

## Conclusion
* the point is in the set iff it is the set's at some factor values
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.mem_toSet_iff_containsAt {pZ : PolyZonotope (Vec 𝕋 n)}
    {x : Vec ℝ n} : -- --- CONCL ---
    x ∈ pZ.toSet ↔ ∃ a β, (∀ k, |a k| ≤ 1) ∧ pZ.ContainsAt a β x := by -- --- PROOF ---
  rw [PolyZonotope.mem_toSet_iff_fiber]
  constructor
  · rintro ⟨a, ha, β, hβ, e, he, rfl⟩
    exact ⟨a, β, ha, hβ, e, he, fun i => rfl⟩
  · rintro ⟨a, β, ha, hβ, e, he, hx⟩
    exact ⟨a, ha, β, hβ, e, he, funext hx⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
