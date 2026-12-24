module

public import CORALean.ContSet.Conversion.Float.Operations.ConZonotope_to_ConPolyZonoEq
public import CORALean.ContSet.ConPolyZono.Float.Theorems.MemNominalSet
public import CORALean.ContSet.ConZonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.HPolytope.Float.Theorems.MemNominalIff
public import CORALean.ContSet.InflatedContSet.Theorems.MonoSubset
public import CORALean.ContSet.PolyLevelSet.Float.Theorems.MemToSetIffOfEqUnit

@[expose] public section

/-!
# CORA's `conPolyZono(cZ)` contains the constrained zonotope

The coefficients are the factors and the rows are the constraints, slack included.

## Inputs
* `cZ` – constrained zonotope

## Hypotheses
* none

## Conclusion
* every point of `cZ` is in the result
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem ConZonotope.conPolyZonoEq_contains (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) : -- --- CONCL ---
    cZ.toSet ⊆ cZ.conPolyZonoEq.toSet := by -- --- PROOF ---
  refine mono_subset (fun x hx => ?_) subset_rfl
  obtain ⟨β, hβ, hP, hx⟩ := ConZonotope.mem_nominalSet_iff.mp hx
  have hm : Real.PolyZonotope.monomial (Real.PolyZonotope.identE cZ.h) β = β :=
    funext fun j => Real.PolyZonotope.monomial_identE β j
  refine ConPolyZono.mem_nominalSet_iff.mpr ⟨β, fun _ => 0, hβ, fun j => j.elim0, ?_,
    fun i => ?_⟩
  · refine (PolyLevelSet.mem_toSet_iff_of_eq_unit (fun _ => rfl) rfl).mpr ⟨hβ, fun i => ?_⟩
    show |(toRealMat cZ.P.Ae *ᵥ Real.PolyZonotope.monomial (Real.PolyZonotope.identE cZ.h) β) i
      - toReal (cZ.P.be i)| ≤ |toReal (cZ.P.be_error i)|
    rw [hm]
    exact (HPolytope.mem_nominal_iff.mp hP).2 i
  · rw [hx i]
    simp only [ConZonotope.conPolyZonoEq, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      Real.PolyZonotope.monomial_identE]
    rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
