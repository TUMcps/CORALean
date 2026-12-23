module

public import CORALean.ContSet.Zonotope.Float.Operations.ReducePCA
public import CORALean.ContSet.Zonotope.Float.Theorems.BoxInBasisMem
public import CORALean.ContSet.Zonotope.Float.Theorems.CoordReachBound
public import CORALean.ContSet.Zonotope.Float.Theorems.InverseResidualBound
public import CORALean.ContSet.Zonotope.Real.Theorems.BasisReach

@[expose] public section

/-!
# `reducePCA` contains the zonotope

`Zonotope.basis_reach` gives the point's offset `G β` as `U w` with `|w| ≤ 2 max r`. Then
`w = Uᵀ G β + (1 - Uᵀ U) w`, whose coordinate `k` is at most `r k + q k · 2 max r`.

## Inputs
* `Z` – zonotope
* `U` – proposed axes, any matrix

## Hypotheses
* none

## Conclusion
* the reduced zonotope contains `Z`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise Matrix FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.reducePCA_outer (Z : Zonotope (Vec 𝕋 n)) (U : Mat 𝕋 n n) : -- --- CONCL ---
    Z.toSet ⊆ (Z.reducePCA U).toSet := by -- --- PROOF ---
  rw [Zonotope.reducePCA]
  split_ifs with hn hq
  · exact subset_rfl
  swap
  · exact subset_rfl
  rintro _ ⟨z, hz, e, he, rfl⟩
  obtain ⟨β, hβ, hzi⟩ := Zonotope.mem_nominalSet_iff.mp hz
  set H : Mat 𝕋 n n := fun i j => U j i with hH
  have hq2 : toReal (maximumOver (Zonotope.inverseResidual H U)) ≤ 1 / 2 := by
    have := toReal_le_of_le hq
    rwa [toReal_half, toReal_one] at this
  -- the coordinates of the offset, and a first bound of them
  set r := Zonotope.coordReach H fun i j => Z.G j i with hr
  set B := maximumOver r with hB
  have hreach := Zonotope.abs_mulVec_le_coordReach H (fun i j => Z.G j i) hβ
  obtain ⟨w, hw, hwb⟩ := Real.Zonotope.basis_reach (toRealMat U) (toRealMat H) hq2
    (fun i => (Zonotope.sum_abs_le_inverseResidual H U i).trans (le_maximumOver _ i))
    (fun l => ∑ j, toReal (Z.G j l) * β j)
    (fun i => (hreach i).trans (le_maximumOver r i))
  have hB2 : 2 * toReal B ≤ toReal (addUp B B) := by linarith [add_le_addUp B B]
  -- the bound axis by axis
  have hwk : ∀ k, |w k| ≤ toReal (Z.step_pcaWidth U k) := fun k => by
    have hsplit : w k = (toRealMat H *ᵥ fun l => ∑ j, toReal (Z.G j l) * β j) k
        + ∑ j, (1 - toRealMat H * toRealMat U) k j * w j := by
      have h : w = toRealMat H *ᵥ (toRealMat U *ᵥ w) + (1 - toRealMat H * toRealMat U) *ᵥ w := by
        rw [sub_mulVec, one_mulVec, ← mulVec_mulVec]; abel
      rw [hw] at h
      exact congrFun h k
    have hrest : |∑ j, (1 - toRealMat H * toRealMat U) k j * w j|
        ≤ toReal (Zonotope.inverseResidual H U k) * toReal (addUp B B) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) (le_trans (Finset.sum_mul _ _ _).ge
        (mul_le_mul_of_nonneg_right (Zonotope.sum_abs_le_inverseResidual H U k)
          ((abs_nonneg _).trans ((hwb k).trans hB2))))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hwb j).trans hB2) (abs_nonneg _)
    -- the two parts, rounded up
    have h1 := mul_le_mulUp (Zonotope.inverseResidual H U k) (addUp B B)
    have h2 := add_le_addUp (r k) (mulUp (Zonotope.inverseResidual H U k) (addUp B B))
    have h3 : toReal (Z.step_pcaWidth U k)
        = toReal (addUp (r k) (mulUp (Zonotope.inverseResidual H U k) (addUp B B))) := by
      simp [Zonotope.step_pcaWidth, hr, hB, hH]
    rw [h3, hsplit]
    linarith [abs_add_le ((toRealMat H *ᵥ fun l => ∑ j, toReal (Z.G j l) * β j) k)
      (∑ j, (1 - toRealMat H * toRealMat U) k j * w j), hreach k]
  refine Zonotope.mem_boxInBasis Z U _ hwk he fun i => ?_
  rw [hzi i]
  exact congrArg _ (congrFun hw i).symm

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
