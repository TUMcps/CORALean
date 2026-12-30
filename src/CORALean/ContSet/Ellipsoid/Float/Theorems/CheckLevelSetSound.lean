module

public import CORALean.ContSet.Ellipsoid.Float.Operations.CheckLevelSet
public import CORALean.ContSet.Ellipsoid.Float.Theorems.HoldsOffsetSound
public import CORALean.ContSet.Ellipsoid.Float.Theorems.InverseExactSound
public import CORALean.ContSet.Ellipsoid.Float.Theorems.HomogeneousFormCenterEq
public import CORALean.ContSet.Ellipsoid.Float.Theorems.SymmOfMulEqOne
public import CORALean.ContSet.Ellipsoid.Float.Theorems.CheckCloseSound

@[expose] public section

/-!
# A function that passes the check is the form of the ellipsoid

## Inputs
* `tol` – tolerance
* `Q` – the shape matrix
* `q` – the center
* `F` – witness generators or function
* `x` – a point

## Hypotheses
* `h` – the check passes

## Conclusion
* there is the inverse `P` of `Q`, and the function of `F` at `x` is within
  `tol · scale · (1 + Σ |x|)²` of `(x - q)ᵀ P (x - q) - 1`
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

theorem Ellipsoid.checkLevelSet_sound {tol : ℚ} {Q : Matrix (Fin n) (Fin n) ℚ} {q : Fin n → ℚ}
    {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ} (h : Ellipsoid.checkLevelSet tol Q q F = true)
    (x : Fin n → ℝ) : -- --- CONCL ---
    ∃ P : Matrix (Fin n) (Fin n) ℚ, Q * P = 1 ∧ ∃ scale : ℚ,
      |Fin.cons 1 x ⬝ᵥ (F.map (Rat.cast : ℚ → ℝ) *ᵥ Fin.cons 1 x) -
        ((x - fun i => (q i : ℝ)) ⬝ᵥ (P.map (Rat.cast : ℚ → ℝ) *ᵥ (x - fun i => (q i : ℝ))) - 1)| ≤
        ((tol * scale : ℚ) : ℝ) * (1 + ∑ i, |x i|) ^ 2 := by -- --- PROOF ---
  simp only [Ellipsoid.checkLevelSet, Bool.and_eq_true] at h
  obtain ⟨hQo, h⟩ := h
  have hQpsd := (Ellipsoid.holdsOffset_sound hQo).1
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i P hP
  obtain ⟨hPQ, -⟩ := Ellipsoid.inverseExact_sound _ _ hP
  have hQs : Qᵀ = Q := by
    ext i j
    have := congrFun (congrFun hQpsd.isHermitian.eq i) j
    simp only [conjTranspose_apply, map_apply, star_trivial, Rat.cast_inj] at this
    exact this
  -- the form of the exact function at `(1, x)`
  have hPs := Ellipsoid.symm_of_mul_eq_one hQs hPQ
  have f1 := Ellipsoid.homogeneousForm_center_eq hPs q (-1) x
  rw [← sub_eq_add_neg] at f1
  have := Ellipsoid.checkClose_sound h (Fin.cons 1 x)
  rw [f1] at this
  have hsum : ∑ i, |(Fin.cons 1 x : Fin (n + 1) → ℝ) i| = 1 + ∑ i, |x i| := by
    simp [Fin.sum_univ_succ]
  rw [hsum] at this
  rw [Rat.cast_neg, Rat.cast_one, ← sub_eq_add_neg] at this
  exact ⟨P, hPQ, _, this⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
