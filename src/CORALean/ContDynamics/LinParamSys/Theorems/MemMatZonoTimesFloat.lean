module

public import CORALean.ContDynamics.LinParamSys.Operations.MatZonoTimesFloat
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesMatZonotopeOuter

@[expose] public section

/-!
# The reordered product of a matrix zonotope and a zonotope holds every product

The generators of `LinParamSys.matZonoTimesFloat` are those of `Zonotope.mtimesMatZonotope` in
another order, so a point keeps its parameters, permuted.

## Inputs
* `M` – matrix zonotope
* `V` – zonotope
* `N` – matrix
* `w` – vector

## Hypotheses
* `hN` – matrix in the matrix zonotope
* `hw` – vector in the zonotope

## Conclusion
* the product lies in the computed set
-/

-- Authors:       Claude Sonnet 5.6, Claude Opus 5.6
-- Written:       25-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.mem_matZonoTimesFloat (M : Zonotope (Mat 𝕋 n m)) (V : Zonotope (Vec 𝕋 m))
    {N : Mat ℝ n m} (hN : N ∈ M.toSet) {w : Vec ℝ m} (hw : w ∈ V.toSet) : -- --- CONCL ---
    N *ᵥ w ∈ (LinParamSys.matZonoTimesFloat M V).toSet := by -- --- PROOF ---
  have h : N *ᵥ w ∈ (Zonotope.mtimesMatZonotope M V).toSet :=
    Zonotope.mtimesMatZonotope_outer M V (Set.mem_biUnion hN (Set.mem_image_of_mem _ hw))
  obtain ⟨z, hz, e, he, hsum⟩ := h
  obtain ⟨β, hβ, hzz⟩ := Zonotope.mem_nominalSet_iff.mp hz
  obtain rfl : z = fun i => toReal ((Zonotope.mtimesMatZonotope M V).c i)
      + ∑ j, toReal ((Zonotope.mtimesMatZonotope M V).G j i) * β j := funext hzz
  unfold LinParamSys.matZonoTimesFloat
  -- the permutation of the generators
  set σ : Fin (M.h * V.h) ≃ Fin (M.h * V.h) := (finCongr (Nat.mul_comm _ _)).trans
    (finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv))
  set ε : Fin (V.h + M.h + M.h * V.h) ≃ Fin (V.h + M.h + M.h * V.h) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) σ).trans finSumFinEquiv)
  refine ⟨_, Zonotope.mem_nominalSet_iff.mpr ⟨fun k => β (ε k), fun k => hβ _, fun i => rfl⟩,
    e, he, ?_⟩
  refine Eq.trans ?_ hsum
  congr 1
  funext i
  congr 1
  exact Equiv.sum_comp ε fun k => toReal ((Zonotope.mtimesMatZonotope M V).G k i) * β k

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
