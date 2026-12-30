module

public import CORALean.ContSet.Ellipsoid.Float.Theorems.SqDotMulVecLe
public import CORALean.ContSet.Ellipsoid.Real.Theorems.MemToSetIffDot
public import CORALean.ContSet.Ellipsoid.Real.Theorems.OfShapeEq

@[expose] public section

/-!
# An invertible shape matrix gives the set by its quadratic form

## Inputs
* `Q` – the shape matrix
* `P` – its inverse
* `q` – the center
* `x` – a point

## Hypotheses
* `hQ` – `Q` is positive semi-definite
* `hP` – `Q P = 1`

## Conclusion
* `x` lies in the ellipsoid iff `(x - q)ᵀ P (x - q) ≤ 1`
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

theorem Ellipsoid.mem_ofShape_iff_inverse {Q P : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (hP : Q * P = 1) (q x : Fin n → ℝ) : -- --- CONCL ---
    x ∈ (Real.Ellipsoid.ofShape Q q).toSet ↔ (x - q) ⬝ᵥ (P *ᵥ (x - q)) ≤ 1 := by -- --- PROOF ---
  rw [Real.Ellipsoid.ofShape_eq hQ, Real.Ellipsoid.mem_toSet_iff_dot]
  set d := x - q with hd
  set y := P *ᵥ d with hy
  have hQy : Q *ᵥ y = d := by rw [hy, mulVec_mulVec, hP, one_mulVec]
  have hyy : y ⬝ᵥ (Q *ᵥ y) = d ⬝ᵥ y := by rw [hQy, dotProduct_comm]
  have h0 : 0 ≤ d ⬝ᵥ y := hyy ▸ by simpa using hQ.dotProduct_mulVec_nonneg y
  constructor
  · intro h
    have h1 := h y
    rw [hyy, dotProduct_comm, abs_of_nonneg h0] at h1
    have h2 := Real.sq_sqrt h0
    nlinarith [Real.sqrt_nonneg (d ⬝ᵥ y)]
  · intro h l
    refine Real.abs_le_sqrt ?_
    have h1 := Ellipsoid.sq_dot_mulVec_le hQ l y
    rw [hQy, dotProduct_comm y d] at h1
    refine h1.trans (mul_le_of_le_one_right ?_ h)
    simpa using hQ.dotProduct_mulVec_nonneg l

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
