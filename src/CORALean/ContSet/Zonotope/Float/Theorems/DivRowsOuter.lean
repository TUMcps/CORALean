module

public import CORALean.ContSet.Zonotope.Float.Operations.DivRows
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.OfEntryBoundsOuter

@[expose] public section

/-!
# The float `Zonotope.divRows` holds every divided point

The exact zonotope of the divided center and generators lies between the rounded quotients, which
`Zonotope.ofEntryBounds_outer` encloses, and a point of the error box is divided into the new one.

## Inputs
* `s` – positive divisors of the rows
* `Z` – zonotope
* `x` – point of the zonotope

## Hypotheses
* `hs` – every divisor is positive
* `hx` – `x` lies in the zonotope

## Conclusion
* the point with its entries divided lies in the result
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.divRows_outer {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i))
    (Z : Zonotope (Vec 𝕋 n)) {x : Vec ℝ n} (hx : x ∈ Z.toSet) : -- --- CONCL ---
    (fun i => x i / toReal (s i)) ∈ (Zonotope.divRows s Z).toSet := by -- --- PROOF ---
  obtain ⟨a, ⟨β, hβ, rfl⟩, e, he, rfl⟩ := hx
  -- the exact quotients of the nominal part
  let R : CORALean.Real.Zonotope (Vec ℝ n) := ⟨Z.h, fun i => toReal (Z.c i) / toReal (s i),
    fun k i => toReal (Z.G k i) / toReal (s i)⟩
  refine Zonotope.ofEntryBounds_outer R _
    (fun i => ⟨divDown_le_div _ _ (hs i), div_le_divUp _ _ (hs i)⟩)
    (fun i k => ⟨divDown_le_div _ _ (hs i), div_le_divUp _ _ (hs i)⟩)
    ⟨_, ⟨β, hβ, rfl⟩, fun i => e i / toReal (s i), fun i => ?_, ?_⟩
  · -- the error box
    obtain ⟨h1, h2⟩ := he i
    exact ⟨(divDown_le_div _ _ (hs i)).trans (div_le_div_of_nonneg_right h1 (hs i).le),
      (div_le_div_of_nonneg_right h2 (hs i).le).trans (div_le_divUp _ _ (hs i))⟩
  · ext i
    simp only [R, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_div,
      Finset.sum_div, mul_div_assoc]
    rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
