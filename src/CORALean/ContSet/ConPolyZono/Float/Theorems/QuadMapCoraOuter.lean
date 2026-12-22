module

public import CORALean.ContSet.ConPolyZono.Float.Operations.QuadMapCora
public import CORALean.ContSet.ConPolyZono.Float.Theorems.MemNominalSet
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemFiberIff
public import CORALean.ContSet.PolyZonotope.Float.Theorems.QuadMapCoraFiber

@[expose] public section

/-!
# `ConPolyZono.quadMapCora` encloses the quadratic image

A point of the set is a point of the polynomial part at factors that satisfy the constraints. Its
quadratic image is a point of `PolyZonotope.quadMapCora` of that part at the same factors
(`quadMapCora_fiber`), which the constraints, kept as they are, still admit.

## Inputs
* `Q` – quadratic form per output coordinate
* `order` – column order of CORA's constructor
* `cPZ` – constrained polynomial zonotope

## Hypotheses
* none

## Conclusion
* the quadratic image of `cPZ` is contained in the computed set
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A monomial over factors renumbered along an equality of their counts. -/
private theorem aux_monomial_cast {r s h : ℕ} (hrs : r = s) (E : Fin s → Fin h → ℕ)
    (a : Fin r → ℝ) (l : Fin h) :
    Real.PolyZonotope.monomial (fun k => E (Fin.cast hrs k)) a l
      = Real.PolyZonotope.monomial E (fun k => a (Fin.cast hrs.symm k)) l := by
  -- the counts are one variable, the casts the identity
  subst hrs
  rfl


-- =======================================  MAIN THEOREM  ======================================= --

theorem ConPolyZono.quadMapCora_outer (Q : Fin m → Mat 𝕋 n n)
    (order : ℕ → Array (Array ℕ) → Array ℕ)
    (cPZ : ConPolyZono 𝕋 (Vec 𝕋 n)) : -- --- CONCL ---
    Real.PolyZonotope.quadEval (fun k => toRealMat (Q k)) '' cPZ.toSet
      ⊆ (cPZ.quadMapCora Q order).toSet := by -- --- PROOF ---
  rintro _ ⟨_, ⟨z, hz, e, he, rfl⟩, rfl⟩
  obtain ⟨a, β, ha, hβ, hc, hz⟩ := ConPolyZono.mem_nominalSet_iff.mp hz
  -- the point is in the fiber of the polynomial part at the factors `a`
  have hfib : z + e ∈ cPZ.toPolyZonotope.fiber a := by
    refine (PolyZonotope.mem_fiber_iff _ _ _).mpr ⟨β, hβ, e, he, ?_⟩
    funext i
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, PolyZonotope.nominal_point_eq, hz i]
    rfl
  -- its image is in the fiber of the mapped part at the same factors
  have h := PolyZonotope.quadMapCora_fiber Q order cPZ.toPolyZonotope ha hfib
  obtain ⟨γ, hγ, e', he', hx⟩ := (PolyZonotope.mem_fiber_iff _ _ _).mp h
  refine ⟨_, ConPolyZono.mem_nominalSet_iff.mpr ⟨a, γ, ha, hγ, hc, fun _ => rfl⟩, e', he', ?_⟩
  rw [hx]
  -- the result stores the mapped part's center, generators and exponents
  funext i
  refine congrArg (fun t => t + ∑ j, toReal ((cPZ.quadMapCora Q order).GI j i) * γ j + e' i) ?_
  rw [PolyZonotope.nominal_point_eq]
  refine congrArg (fun t => toReal ((cPZ.quadMapCora Q order).c i) + t)
    (Finset.sum_congr rfl fun l _ => congrArg (toReal ((cPZ.quadMapCora Q order).G l i) * ·) ?_)
  exact aux_monomial_cast (PolyZonotope.quadMapCora_p Q order cPZ.toPolyZonotope).symm _ a l

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
