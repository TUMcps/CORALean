module

public import CORALean.ContSet.Zonotope.Float.Theorems.LinCombWitness

@[expose] public section

/-!
# `Zonotope.linComb` contains every segment between the two zonotopes

The point of a segment is found at the factors `linComb_witness` names: the exact `linComb`
argument's, with every rounding in the box. The count is still `h₁ + h₂ + 1`.

## Inputs
* `Z₁` – first zonotope
* `Z₂` – second zonotope

## Hypotheses
* none

## Conclusion
* every segment between the two sets lies in the combination
-/

-- Authors:       Claude Opus 5, Claude Sonnet 5.6
-- Written:       19-August-2026
-- Last update:   28-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n h₁ h₂ : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.linComb_outer (Z₁ Z₂ : Zonotope (Vec 𝕋 n)) : -- --- CONCL ---
    Set.linComb Z₁.toSet Z₂.toSet ⊆ (Z₁.linComb Z₂).toSet := by -- --- PROOF ---
  rintro _ ⟨_, ⟨z₁, hz₁, e₁, he₁, rfl⟩, _, ⟨z₂, hz₂, e₂, he₂, rfl⟩, lam, ⟨hl0, hl1⟩, rfl⟩
  obtain ⟨β₁, hβ₁, h₁⟩ := Zonotope.mem_nominalSet_iff.mp hz₁
  obtain ⟨β₂, hβ₂, h₂⟩ := Zonotope.mem_nominalSet_iff.mp hz₂
  obtain ⟨hw, r, hr, h⟩ := Zonotope.linComb_witness Z₁ Z₂ β₁ β₂ hβ₁ hβ₂ hl0 hl1 he₁ he₂
  refine ⟨_, Zonotope.mem_nominalSet_iff.mpr ⟨_, hw, fun _ => rfl⟩, r, hr, ?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₁ i, h₂ i]
  exact (h i).symm

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
