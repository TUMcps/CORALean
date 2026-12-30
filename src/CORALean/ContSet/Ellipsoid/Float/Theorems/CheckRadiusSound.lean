module

public import CORALean.ContSet.Ellipsoid.Float.Operations.CheckRadius
public import CORALean.ContSet.Ellipsoid.Float.Theorems.HoldsOffsetSound
public import CORALean.ContSet.Ellipsoid.Real.Theorems.MemToSetIffDot
public import CORALean.ContSet.Ellipsoid.Real.Theorems.OfShapeEq

@[expose] public section

/-!
# A radius that passes the check is the radius

## Inputs
* `tol` – tolerance
* `r` – the claimed radius
* `Q` – the shape matrix
* `v` – the claimed value or witness

## Hypotheses
* `h` – the check passes
* `hQ` – `Q` is positive semi-definite

## Conclusion
* every point is within `r √(1 + tol)` of the center, and some direction reaches `r √(1 - tol)`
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

theorem Ellipsoid.checkRadius_sound {tol r : ℚ} {Q : Matrix (Fin n) (Fin n) ℚ} {v : Fin n → ℚ}
    (h : Ellipsoid.checkRadius tol Q r v = true)
    (hQ : (Q.map (Rat.cast : ℚ → ℝ)).PosSemidef) : -- --- CONCL ---
    (∀ l : Fin n → ℝ, l ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ l) ≤ (r : ℝ) ^ 2 * (1 + tol) * (l ⬝ᵥ l)) ∧
      (∀ c : Fin n → ℝ, ∀ x ∈ (Real.Ellipsoid.ofShape (Q.map (Rat.cast : ℚ → ℝ)) c).toSet,
        (x - c) ⬝ᵥ (x - c) ≤ (r : ℝ) ^ 2 * (1 + tol)) ∧
      v ≠ 0 ∧ r ^ 2 * (1 - tol) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v) := by -- --- PROOF ---
  simp only [Ellipsoid.checkRadius, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hr, ht0⟩, -⟩, hup⟩, hv, hlow⟩ := h
  -- the upper bound: the form of `r² (1 + tol) I - Q` is not negative
  have hpsd := (Ellipsoid.holdsOffset_sound hup).1
  have hmap : (Matrix.map (fun i j => (if i = j then r ^ 2 * (1 + tol) else 0) - Q i j)
      (Rat.cast : ℚ → ℝ)) = ((r : ℝ) ^ 2 * (1 + tol)) • 1 - Q.map (Rat.cast : ℚ → ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have key : ∀ l : Fin n → ℝ,
      l ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ l) ≤ (r : ℝ) ^ 2 * (1 + tol) * (l ⬝ᵥ l) := fun l => by
    have := hpsd.dotProduct_mulVec_nonneg l
    rw [hmap] at this
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at this
    linarith
  -- a point of the ellipsoid, read along its own offset `d`
  refine ⟨key, fun c x hx => ?_, hv, hlow⟩
  rw [Real.Ellipsoid.ofShape_eq hQ, Real.Ellipsoid.mem_toSet_iff_dot] at hx
  set d := x - c with hd
  have h1 := hx d
  have hR : (0 : ℝ) ≤ (r : ℝ) ^ 2 * (1 + tol) := by
    have : (0 : ℝ) ≤ tol := by exact_mod_cast ht0
    positivity
  have hdd : 0 ≤ d ⬝ᵥ d := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h2 := Real.sq_sqrt (show 0 ≤ d ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ d) by
    simpa using hQ.dotProduct_mulVec_nonneg d)
  rw [abs_of_nonneg hdd] at h1
  have h3 : (d ⬝ᵥ d) ^ 2 ≤ (r : ℝ) ^ 2 * (1 + tol) * (d ⬝ᵥ d) := by
    nlinarith [Real.sqrt_nonneg (d ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ d)), key d]
  rcases hdd.eq_or_lt with h0 | h0
  · exact h0 ▸ hR
  · exact le_of_mul_le_mul_right (by nlinarith) h0

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
