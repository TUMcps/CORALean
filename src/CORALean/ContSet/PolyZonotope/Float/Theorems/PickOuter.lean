module

public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemToSetIffFiber
public import CORALean.ContSet.PolyZonotope.Float.Theorems.PickFiber

@[expose] public section

/-!
# Picking generators encloses

If the index map is injective and the generators it leaves out are zero, a point at the factors
`a` keeps its value: the sum over the picked generators is the sum over all, the others adding
zero. Otherwise `pick` returns the set.

## Inputs
* `pZ` – polynomial zonotope
* `m` – number of generators picked
* `idx` – the generator behind each

## Hypotheses
* none

## Conclusion
* the set is contained in the picked one
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       13-November-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.pick_outer (pZ : PolyZonotope (Vec 𝕋 n)) (m : ℕ)
    (idx : Fin m → ℕ) :
    pZ.toSet ⊆ (pZ.pick m idx).toSet := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := (PolyZonotope.mem_toSet_iff_fiber pZ x).mp hx
  exact (PolyZonotope.mem_toSet_iff_fiber _ x).mpr
    ⟨_, fun _ => ha _, PolyZonotope.pick_fiber pZ m idx hxa⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
