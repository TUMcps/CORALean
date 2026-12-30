module

public import CORALean.ContSet.Ellipsoid.Float.Operations.CheckQuadForm
public import CORALean.ContSet.Ellipsoid.Float.Theorems.HoldsOffsetSound
public import CORALean.ContSet.Ellipsoid.Float.Theorems.SqDotMulVecLe

@[expose] public section

/-!
# A value that passes the check is `pᵀ Q⁻¹ p`

## Inputs
* `tol` – tolerance
* `s` – the claimed value
* `Q` – the shape matrix
* `p` – the point or offset

## Hypotheses
* `h` – the check passes

## Conclusion
* there is `y` with `Q y = p`, `s` is near `p ⬝ y`, and `p ⬝ y` is the least `t²` with `p` in `t`
  times the ellipsoid about the origin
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

theorem Ellipsoid.checkQuadForm_sound {tol s : ℚ} {Q : Matrix (Fin n) (Fin n) ℚ} {p : Fin n → ℚ}
    (h : Ellipsoid.checkQuadForm tol Q p s = true) : -- --- CONCL ---
    ∃ y : Fin n → ℚ, Q *ᵥ y = p ∧ |s - p ⬝ᵥ y| ≤ tol * (|p ⬝ᵥ y| + 1) ∧
      (∀ l : Fin n → ℝ, (l ⬝ᵥ fun i => (p i : ℝ)) ^ 2 ≤
        ((p ⬝ᵥ y : ℚ) : ℝ) * (l ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ l))) ∧
      ∀ t : ℝ, (∀ l : Fin n → ℝ, (l ⬝ᵥ fun i => (p i : ℝ)) ^ 2 ≤
        t * (l ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ l))) → 0 ≤ t →
        ((p ⬝ᵥ y : ℚ) : ℝ) ≤ t := by -- --- PROOF ---
  simp only [Ellipsoid.checkQuadForm, Bool.and_eq_true] at h
  obtain ⟨hpsd, h⟩ := h
  have hQ := (Ellipsoid.holdsOffset_sound hpsd).1
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i z _
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hy, hs⟩ := h
  set y : Fin n → ℚ := fun i => z.getD i 0 with hyd
  set yr : Fin n → ℝ := fun i => (y i : ℝ) with hyr
  -- the solution over the reals, and Cauchy-Schwarz with it
  have hQy : Q.map (Rat.cast : ℚ → ℝ) *ᵥ yr = fun i => (p i : ℝ) := by
    funext i
    have := (RingHom.map_mulVec (Rat.castHom ℝ) Q y i).symm
    simpa [hy, Function.comp_def] using this
  have hpy : (yr ⬝ᵥ fun i => (p i : ℝ)) = ((p ⬝ᵥ y : ℚ) : ℝ) := by
    simp [dotProduct, hyr, mul_comm]
  have hcs : ∀ l : Fin n → ℝ, (l ⬝ᵥ fun i => (p i : ℝ)) ^ 2 ≤
      ((p ⬝ᵥ y : ℚ) : ℝ) * (l ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ l)) := fun l => by
    have := Ellipsoid.sq_dot_mulVec_le hQ l yr
    rw [hQy, hpy] at this
    linarith
  -- no smaller `t`: the inequality at `l = y`
  refine ⟨y, hy, hs, hcs, fun t ht ht0 => ?_⟩
  have h1 := ht yr
  rw [hpy, hQy, hpy] at h1
  have h0 : (0 : ℝ) ≤ ((p ⬝ᵥ y : ℚ) : ℝ) := by
    have := hQ.dotProduct_mulVec_nonneg yr
    rw [star_trivial, hQy, hpy] at this
    exact this
  rcases h0.eq_or_lt with h0' | h0'
  · exact h0' ▸ ht0
  · exact le_of_mul_le_mul_right (by nlinarith) h0'

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
