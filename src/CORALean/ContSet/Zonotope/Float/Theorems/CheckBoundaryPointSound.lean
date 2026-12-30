module

public import CORALean.ContSet.Zonotope.Float.Operations.CheckBoundaryPoint
public import CORALean.ContSet.Zonotope.Real.Zonotope
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A point that passes the check is where the ray leaves the zonotope

## Inputs
* `k` – number of generators or vectors
* `tol` – tolerance
* `c` – the center or constant
* `x` – a point
* `dir` – direction of the ray
* `l` – normal of a supporting hyperplane
* `G` – the generators
* `β` – factors of a point near `x`

## Hypotheses
* `h` – the check passes

## Conclusion
* a point of the zonotope is within `tol` of `x` in every coordinate, and `x + t dir` is outside
  the zonotope for every `t` with `tol < t · (lᵀ dir)`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.checkBoundaryPoint_sound {k : ℕ} {tol : ℚ} {c x dir l : Fin n → ℚ}
    {G : Fin k → Fin n → ℚ} {β : Fin k → ℚ}
    (h : Zonotope.checkBoundaryPoint tol c G x dir β l = true) : -- --- CONCL ---
    let Z : Real.Zonotope (Fin n → ℝ) := ⟨k, fun i => (c i : ℝ), fun j i => (G j i : ℝ)⟩
    (∃ z ∈ Z.toSet, ∀ i, |z i - (x i : ℝ)| ≤ tol) ∧
      ∀ t : ℝ, (tol : ℝ) < t * ((l ⬝ᵥ dir : ℚ) : ℝ) →
        (fun i => (x i : ℝ) + t * (dir i : ℝ)) ∉ Z.toSet := by -- --- PROOF ---
  intro Z
  simp only [Zonotope.checkBoundaryPoint, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, hβ⟩, hz⟩, hl⟩, -⟩ := h
  refine ⟨⟨fun i => (c i : ℝ) + ∑ j, (β j : ℝ) * (G j i : ℝ),
    ⟨fun j => (β j : ℝ), fun j => by
      simpa only [← Rat.cast_abs, ← Rat.cast_one (α := ℝ), Rat.cast_le] using hβ j, ?_⟩,
    fun i => ?_⟩, fun t ht hm => ?_⟩
  · funext i
    simp [Z, Finset.sum_apply]
  · have := (Rat.cast_le (K := ℝ)).mpr (hz i)
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_add, Rat.cast_sum, Rat.cast_mul] using this
  · obtain ⟨γ, hγ, e⟩ := hm
    -- the direction `l` separates: no point of the zonotope is farther along it
    set lr : Fin n → ℝ := fun i => (l i : ℝ) with hlr
    have cast_dot : ∀ v : Fin n → ℚ, (lr ⬝ᵥ fun i => (v i : ℝ)) = ((l ⬝ᵥ v : ℚ) : ℝ) := by
      intro v
      simp [dotProduct, hlr]
    have h1 := congrArg (fun w => lr ⬝ᵥ w) e
    have h2 : (lr ⬝ᵥ fun i => (x i : ℝ) + t * (dir i : ℝ)) =
        ((l ⬝ᵥ x : ℚ) : ℝ) + t * ((l ⬝ᵥ dir : ℚ) : ℝ) := by
      rw [← cast_dot, ← cast_dot]
      simp only [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : (lr ⬝ᵥ (Z.c + ∑ j, γ j • Z.G j)) =
        ((l ⬝ᵥ c : ℚ) : ℝ) + ∑ j, γ j * ((l ⬝ᵥ G j : ℚ) : ℝ) := by
      rw [dotProduct_add, dotProduct_sum]
      congr 1
      · exact cast_dot c
      · exact Finset.sum_congr rfl fun j _ => by
          rw [dotProduct_smul, smul_eq_mul, ← cast_dot]
    -- every factor is at most one
    have h4 : ∑ j, γ j * ((l ⬝ᵥ G j : ℚ) : ℝ) ≤ ∑ j, |((l ⬝ᵥ G j : ℚ) : ℝ)| := by
      refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hγ j)
    have h5 := (Rat.cast_le (K := ℝ)).mpr hl
    simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_sum, Rat.cast_abs] at h5
    have h6 : (lr ⬝ᵥ fun i => (x i : ℝ) + t * (dir i : ℝ)) = lr ⬝ᵥ (Z.c + ∑ j, γ j • Z.G j) := h1
    rw [h2, h3] at h6
    linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
