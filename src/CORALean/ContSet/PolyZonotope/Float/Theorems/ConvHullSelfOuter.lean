module

public import CORALean.ContSet.PolyZonotope.Float.Operations.ConvHullSelf
public import CORALean.ContSet.PolyZonotope.Float.Theorems.CombinationsOuter
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# `PolyZonotope.convHullSelf` contains the convex hull, over a floating-point scalar

A point of the hull is a combination of affinely independent points of the set (Carathéodory), at
most `n + 1` of them, which `PolyZonotope.combinations` holds.

## Inputs
* `pZ` – polynomial zonotope

## Hypotheses
* none

## Conclusion
* the convex hull of the set is in the result
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.convHullSelf_outer (pZ : PolyZonotope (Vec 𝕋 n)) : -- --- CONCL ---
    convexHull ℝ pZ.toSet ⊆ pZ.convHullSelf.toSet := by -- --- PROOF ---
  intro x hx
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨u, hu, hai, hxu⟩ := hx
  refine (pZ.combinations_outer (n + 1)).1 u hu ?_ hxu
  have := hai.card_le_finrank_succ
  simpa using this.trans (Nat.succ_le_succ (Submodule.finrank_le _))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
