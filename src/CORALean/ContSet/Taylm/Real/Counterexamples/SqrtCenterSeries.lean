module

public import CORALean.ContSet.Taylm.Real.Taylm
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

/-!
# The center of a coefficient alone is no enclosure

CORA.cpp expands an elementary function with each Taylor coefficient replaced by the center of its
interval and drops the distance. At the constant model `2` the series of `√` is the center of an
interval around `√2`, a rational number, and the Lagrange remainder of a constant is `0`: that
model does not enclose `√2`. `Taylm.composeLagrange` adds the distance.

## Inputs
* `n` – number of variables
* `N` – order
* `a` – center

## Hypotheses
* none

## Conclusion
* the model of the center encloses no `√2`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.not_encloses_sqrt_center {n : ℕ} (N : ℕ) (a : ℚ) : -- --- CONCL ---
    ¬ (⟨[((a : ℝ), 0)], ⟨0, 0⟩, N⟩ : Taylm n).Encloses fun _ => √2 := by -- --- PROOF ---
  intro h
  have := h 0 (by simp [Taylm.box])
  simp only [Taylm.poly, Taylm.polyOf, Taylm.monomial, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, add_zero] at this
  -- the root would be the rational center
  exact irrational_sqrt_two ⟨a, by linarith [this.1, this.2]⟩

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
