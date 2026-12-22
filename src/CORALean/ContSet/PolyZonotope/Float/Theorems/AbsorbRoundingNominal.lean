module

public import CORALean.ContSet.PolyZonotope.Float.Theorems.AbsorbRoundingFiber
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemToSetIffFiber

@[expose] public section

/-!
# `absorbRounding` empties the box without losing a point, over the nominal set

A point of the set lies in the fiber at some factors, and is the absorbed set's nominal point at
them and at values of the new factors (`absorbRounding_fiber`).

## Inputs
* `pZ` – polynomial zonotope

## Hypotheses
* none

## Conclusion
* the set lies in the nominal set of the absorbed one
-/

-- Authors:       Claude Opus 5, Claude Opus 5.6
-- Written:       02-September-2026
-- Last update:   05-September-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.absorbRounding_nominal (pZ : PolyZonotope (Vec 𝕋 n)) : -- --- CONCL ---
    pZ.toSet ⊆ nominalSet pZ.absorbRounding := by -- --- PROOF ---
  intro x hx
  obtain ⟨a, ha, hxa⟩ := (PolyZonotope.mem_toSet_iff_fiber pZ x).mp hx
  obtain ⟨γ, hγ, hpt⟩ := PolyZonotope.absorbRounding_fiber pZ hxa
  refine PolyZonotope.mem_nominalSet_iff.mpr ⟨Fin.append a γ, Fin.elim0,
    Fin.addCases (fun k => by simpa using ha k) (fun k => by simpa using hγ k),
    fun j => j.elim0, fun i => ?_⟩
  -- no independent generators are left
  rw [hpt, PolyZonotope.nominal_point_eq]
  exact (add_zero _).symm

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
