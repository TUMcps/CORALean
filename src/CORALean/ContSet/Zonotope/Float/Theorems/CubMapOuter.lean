module

public import CORALean.ContSet.Zonotope.Float.Theorems.AbsorbRoundingIfAnyNominal
public import CORALean.ContSet.Zonotope.Float.Theorems.CubMapFactors

@[expose] public section

/-!
# `Zonotope.cubMap` over-approximates the cubic map, over a floating-point scalar

Every point of the operand, box included, is a point of the nominal set of `absorbRoundingIfAny`.
Its cubic image has the coefficients of `Real.Zonotope.cubMap_coeff` over all ordered triples; the
generators off the kept monomials are zero, so the sum runs over the kept ones. The stored center
and generators are off by at most the gaps in the box (`cubMapMonomial_bracket`). Outer only: the
monomials `β_x β_y β_w` of the factors are tied to each other, and a zonotope frees them.

## Inputs
* `T` – cubic tensor
* `Z` – zonotope

## Hypotheses
* none

## Conclusion
* cubic image is contained in the computed zonotope
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       12-October-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.cubMap_outer (T : Fin m → Fin n → Mat 𝕋 n n)
    (Z : Zonotope (Vec 𝕋 n)) : -- --- CONCL ---
    Real.PolyZonotope.cubEval (fun i k => toRealMat (T i k)) '' Z.toSet
      ⊆ (Z.cubMap T).toSet := by -- --- PROOF ---
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨p, hp, hxp⟩ := Zonotope.mem_nominalSet_iff.mp
    (Zonotope.absorbRoundingIfAny_nominal Z hx)
  have hx' : x = toRealVec Z.absorbRoundingIfAny.c
      + ∑ j, p j • toRealVec (Z.absorbRoundingIfAny.G j) := by
    funext i
    simp [hxp i, Finset.sum_apply, mul_comm, toRealVec]
  obtain ⟨γ, hγ, -, -, e, he, heq⟩ := Zonotope.cubMap_factors T Z p hp
  -- the nominal point of the result, and its box
  refine ⟨_, Zonotope.mem_nominalSet_iff.mpr ⟨γ, hγ, fun _ => rfl⟩, e, he, ?_⟩
  rw [hx', heq]
  rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
