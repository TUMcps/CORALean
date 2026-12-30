module

public import CORALean.ContSet.Ellipsoid.Float.Theorems.HomogeneousFormEq

@[expose] public section

/-!
# The form of the matrix of a centered quadratic function

## Inputs
* `P` – a symmetric matrix
* `q` – the center
* `k` – a constant
* `x` – a point

## Hypotheses
* `hP` – `P` is symmetric

## Conclusion
* the form of `homogeneousForm (qᵀ P q + k) (P q) P` at `(1, x)` is `(x - q)ᵀ P (x - q) + k`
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

theorem Ellipsoid.homogeneousForm_center_eq {P : Matrix (Fin n) (Fin n) ℚ} (hP : Pᵀ = P)
    (q : Fin n → ℚ) (k : ℚ) (x : Fin n → ℝ) : -- --- CONCL ---
    Fin.cons 1 x ⬝ᵥ ((Ellipsoid.homogeneousForm (q ⬝ᵥ (P *ᵥ q) + k) (P *ᵥ q) P).map
      (Rat.cast : ℚ → ℝ) *ᵥ Fin.cons 1 x) =
      (x - fun i => (q i : ℝ)) ⬝ᵥ (P.map (Rat.cast : ℚ → ℝ) *ᵥ (x - fun i => (q i : ℝ))) +
        k := by -- --- PROOF ---
  rw [Ellipsoid.homogeneousForm_eq]
  set qr : Fin n → ℝ := fun i => (q i : ℝ) with hq
  set Pr := P.map (Rat.cast : ℚ → ℝ) with hPr
  have hPt : Prᵀ = Pr := by rw [hPr, ← transpose_map, hP]
  have h1 : (fun i => (((P *ᵥ q) i : ℚ) : ℝ)) = Pr *ᵥ qr := by
    funext i
    exact RingHom.map_mulVec (Rat.castHom ℝ) P q i
  have h2 : ((q ⬝ᵥ (P *ᵥ q) : ℚ) : ℝ) = qr ⬝ᵥ (Pr *ᵥ qr) := by
    have := RingHom.map_dotProduct (Rat.castHom ℝ) q (P *ᵥ q)
    simp only [Rat.coe_castHom, Function.comp_def] at this
    rw [this, h1]
  have h3 : qr ⬝ᵥ (Pr *ᵥ x) = x ⬝ᵥ (Pr *ᵥ qr) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hPt, dotProduct_comm]
  rw [h1, Rat.cast_add, h2, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h3,
    dotProduct_comm (Pr *ᵥ qr)]
  ring

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
