module

public import CORALean.ContSet.Zonotope.Float.Operations.DirReach
public import CORALean.Global.Float.EuclideanNorm
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A reached point lies within the reach of the generators

For `G γ = p` with `|γ_j| ≤ s` the product `|a·p|` is at most `s` times `Zonotope.dirReach`.

## Inputs
* `Z` – zonotope
* `a` – direction
* `p` – point
* `γ` – coefficients of the generators
* `s` – bound of the coefficients

## Hypotheses
* `hγ` – the coefficients reach the point
* `hs0` – the bound is not negative
* `hs` – the coefficients are within the bound

## Conclusion
* product within the reach
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- `|a·p|` is at most `s` times the rounded `Σ_j |a·g_j|`, where `G γ = p` and `|γ_j| ≤ s`. -/
theorem Zonotope.abs_dot_le_dirReach (Z : Zonotope (Vec 𝕋 (n + 1))) (a p : Vec 𝕋 (n + 1))
    (γ : Fin Z.h → ℝ) (hγ : ∀ k, ∑ j, toReal (Z.G j k) * γ j = toReal (p k)) (s : ℝ)
    (hs0 : 0 ≤ s) (hs : ∀ j, |γ j| ≤ s) : -- --- CONCL ---
    |∑ k, toReal (a k) * toReal (p k)| ≤ s * toReal (Z.dirReach a) := by -- --- PROOF ---
  have hterm : ∀ j, |∑ k, toReal (a k) * toReal (Z.G j k)|
      ≤ toReal (maximum (dotUp a (Z.G j)) (neg (dotDown a (Z.G j)))) := fun j => by
    rw [toReal_maximum, toReal_neg]
    have h1 := le_dotUp a (Z.G j)
    have h2 := dotDown_le a (Z.G j)
    have h3 := le_max_left (toReal (dotUp a (Z.G j))) (-toReal (dotDown a (Z.G j)))
    have h4 := le_max_right (toReal (dotUp a (Z.G j))) (-toReal (dotDown a (Z.G j)))
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  -- `a·p` is the sum of `γ_j (a·g_j)`
  have heq : ∑ k, toReal (a k) * toReal (p k)
      = ∑ j, γ j * ∑ k, toReal (a k) * toReal (Z.G j k) := by
    have : ∀ k, toReal (a k) * toReal (p k)
        = ∑ j, γ j * (toReal (a k) * toReal (Z.G j k)) := fun k => by
      rw [← hγ k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  -- each term is at most `s` times the rounded `|a·g_j|`
  have hbound : ∀ j, |γ j * ∑ k, toReal (a k) * toReal (Z.G j k)|
      ≤ s * toReal (maximum (dotUp a (Z.G j)) (neg (dotDown a (Z.G j)))) := fun j => by
    rw [abs_mul]
    exact mul_le_mul (hs j) (hterm j) (abs_nonneg _) hs0
  rw [heq]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _)
    (le_trans (Finset.sum_le_sum fun j _ => hbound j) ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sumUp _) hs0

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
