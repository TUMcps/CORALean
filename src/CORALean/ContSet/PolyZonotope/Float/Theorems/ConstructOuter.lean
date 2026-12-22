module

public import CORALean.ContSet.PolyZonotope.Float.Theorems.ConstructFiber
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemToSetIffFiber

@[expose] public section

/-!
# CORA's constructor encloses

The three steps each enclose: `pick` of the nonzero generators, `compactGens`, `pick` of the
order.

## Inputs
* `pZ` – polynomial zonotope
* `order` – the order of the merged classes

## Hypotheses
* none

## Conclusion
* the set is contained in the constructed one
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       13-November-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.construct_outer (pZ : PolyZonotope (Vec 𝕋 n))
    (order : ℕ → Array (Array ℕ) → Array ℕ) : pZ.toSet ⊆ (pZ.construct order).toSet := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := (PolyZonotope.mem_toSet_iff_fiber pZ x).mp hx
  exact (PolyZonotope.mem_toSet_iff_fiber _ x).mpr
    ⟨_, fun _ => ha _, PolyZonotope.construct_fiber pZ order ha hxa⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
