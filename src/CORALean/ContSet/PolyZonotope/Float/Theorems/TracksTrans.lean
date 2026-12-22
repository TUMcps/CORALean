module

public import CORALean.ContSet.PolyZonotope.Float.Definitions.Tracks

@[expose] public section

/-!
# Tracking composes on polynomial zonotopes

The factor values of a point of `X` give the point of `Y` the same monomials and the same first
independent values, and those of `Y` the point of `Z`, so `Z` keeps the generators of `X` in front.

## Inputs
* `X` – polynomial zonotope
* `Y` – image under the first map
* `Z` – image of `Y` under the second map
* `f` – first map
* `g` – second map

## Hypotheses
* `hg` – `Z` tracks the second map over `Y`
* `hf` – `Y` tracks the first map over `X`

## Conclusion
* `Z` tracks the composite over `X`
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.Tracks.trans {X : PolyZonotope (Vec 𝕋 n)} {Y : PolyZonotope (Vec 𝕋 m)}
    {Z : PolyZonotope (Vec 𝕋 k)} {f : Vec ℝ n → Vec ℝ m} {g : Vec ℝ m → Vec ℝ k}
    (hg : Y.Tracks Z g) (hf : X.Tracks Y f) : -- --- CONCL ---
    X.Tracks Z (g ∘ f) := by -- --- PROOF ---
  obtain ⟨hh₁, hq₁, H₁⟩ := hf
  obtain ⟨hh₂, hq₂, H₂⟩ := hg
  refine ⟨hh₁.trans hh₂, hq₁.trans hq₂, fun a β x ha hx => ?_⟩
  obtain ⟨a₁, γ₁, ha₁, hE₁, hγ₁, hy⟩ := H₁ a β x ha hx
  obtain ⟨a₂, γ₂, ha₂, hE₂, hγ₂, hz⟩ := H₂ a₁ γ₁ (f x) ha₁ hy
  exact ⟨a₂, γ₂, ha₂, fun l => (hE₂ (Fin.cast hh₁ l)).trans (hE₁ l),
    fun j => (hγ₂ (Fin.castLE hq₁ j)).trans (hγ₁ j), hz⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
