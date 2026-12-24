module

public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Operations.ReduceMethC
public import CORALean.ContSet.Zonotope.Float.Theorems.BoxInBasisMem
public import CORALean.ContSet.Zonotope.Float.Theorems.CoordReachBound
public import CORALean.ContSet.Zonotope.Float.Theorems.InverseResidualBound
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.Zonotope.Float.Theorems.MemGeneratorError
public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.ContSet.Zonotope.Real.Theorems.BasisReach
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter

@[expose] public section

/-!
# `Zonotope.reduceMethC` over-approximates the zonotope

Where the check passes, `Zonotope.basis_reach` places every point `G β` of the zonotope in the
chosen basis, at coordinates of magnitude at most `2 step_methCReach`, which `ρ` rounds up. Those
coordinates over `ρ` are coefficients in `[-1,1]` of the generators `ρ P`, and the stored
generators, being rounded down, fall short of them by what `generatorError` holds. Where the check
fails, or the order is already low, the zonotope is returned and there is nothing to show.

Outer, never exact: the parallelotope contains the zonotope.

## Inputs
* `Z` – zonotope
* `o` – target order

## Hypotheses
* none

## Conclusion
* zonotope is contained in its parallelotope reduction
-/

-- Authors:       Claude Opus 5.5
-- Written:       04-October-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise Matrix FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.reduceMethC_outer (Z : Zonotope (Vec 𝕋 n)) (o : ℕ) : -- --- CONCL ---
    Z.toSet ⊆ (Z.reduceMethC o).toSet := by -- --- PROOF ---
  by_cases hlt : o * n < Z.h
  swap
  · simp only [Zonotope.reduceMethC, Interval.storeMat_inf, if_neg hlt]
    exact subset_rfl
  by_cases hq : le (maximumOver
      (Zonotope.inverseResidual (Zonotope.basisInverse Z.methCBasis) Z.methCBasis))
      (half one) = true
  swap
  · simp only [Zonotope.reduceMethC, Interval.storeMat_inf, if_pos hlt, hq]
    exact subset_rfl
  simp only [Zonotope.reduceMethC, Interval.storeMat_inf, if_pos hlt, hq, if_true]
  rintro _ ⟨z, hz, e, he, rfl⟩
  obtain ⟨β, hβ, hzi⟩ := Zonotope.mem_nominalSet_iff.mp hz
  -- the basis, its candidate inverse, and what the check certifies
  set P := Z.methCBasis with hP
  set H := Zonotope.basisInverse P with hH
  have hqle : toReal (maximumOver (Zonotope.inverseResidual H P)) ≤ 1 / 2 := by
    have := toReal_le_of_le hq
    rwa [toReal_half, toReal_one] at this
  -- the coordinates of the point's offset in the basis, one bound for all
  set B := maximumOver (Zonotope.coordReach H fun i j => Z.G j i)
  obtain ⟨w, hw, hwb⟩ := Real.Zonotope.basis_reach (toRealMat P) (toRealMat H) hqle
    (fun i => (Zonotope.sum_abs_le_inverseResidual H P i).trans (le_maximumOver _ i))
    (fun l => ∑ j, toReal (Z.G j l) * β j)
    (fun i => (Zonotope.abs_mulVec_le_coordReach H (fun i j => Z.G j i) hβ i).trans
      (le_maximumOver _ i))
  refine Zonotope.mem_boxInBasis Z P _
    (fun k => (hwb k).trans (by linarith [add_le_addUp B B])) he fun i => ?_
  rw [hzi i]
  exact congrArg _ (congrFun hw i).symm

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
