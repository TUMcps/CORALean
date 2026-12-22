module

public import CORALean.ContSet.PolyZonotope.Float.Theorems.FoldConstantsFiber
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemToSetIffFiber

@[expose] public section

/-!
# `PolyZonotope.foldConstants` encloses the set

A generator without a factor has the monomial one, so it moves into the center; the sums stored
rounded up are off by at most the widths added up beside them, which the error box takes.

## Inputs
* `pZ` – polynomial zonotope

## Hypotheses
* none

## Conclusion
* the set is contained in the folded set
-/

-- Authors:       Claude Opus 5.5
-- Written:       20-November-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.foldConstants_outer (pZ : PolyZonotope (Vec 𝕋 n)) :
    pZ.toSet ⊆ pZ.foldConstants.toSet := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := (PolyZonotope.mem_toSet_iff_fiber pZ x).mp hx
  exact (PolyZonotope.mem_toSet_iff_fiber _ x).mpr
    ⟨a, ha, PolyZonotope.foldConstants_fiber pZ hxa⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
