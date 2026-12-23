module

public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.Global.Float.SoundFloatArithmetic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# `Zonotope.coordReach` bounds the coordinates of the generators' points

Every entry of `H G` is between its two roundings and times a coefficient of magnitude at most one.

## Inputs
* `H` – matrix
* `G` – generators, one per column
* `β` – coefficients
* `i` – row

## Hypotheses
* `hβ` – the coefficients are in the unit box

## Conclusion
* the coordinate is at most the bound
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n h : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.abs_mulVec_le_coordReach (H : Mat 𝕋 n n) (G : Mat 𝕋 n h) {β : Vec ℝ h}
    (hβ : ∀ j, |β j| ≤ 1) (i : Fin n) : -- --- CONCL ---
    |(toRealMat H *ᵥ fun l => ∑ j, toReal (G l j) * β j) i|
      ≤ toReal (Zonotope.coordReach H G i) := by -- --- PROOF ---
  -- the product, regrouped by generator
  have hre : (toRealMat H *ᵥ fun l => ∑ j, toReal (G l j) * β j) i
      = ∑ j, (∑ l, toReal (H i l) * toReal (G l j)) * β j := by
    simp only [Matrix.mulVec, dotProduct, toRealMat, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hre]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_le_sumUp _)
  -- the entry of `H G` between its two roundings, times a coefficient of magnitude at most one
  have hd := dotDown_le (H i) fun l => G l j
  have hu := le_dotUp (H i) fun l => G l j
  rw [abs_mul]
  refine le_trans (mul_le_of_le_one_right (abs_nonneg _) (hβ j)) ?_
  rw [toReal_maximum, toReal_absolute, toReal_absolute]
  exact abs_le_max_abs_abs hd hu

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
