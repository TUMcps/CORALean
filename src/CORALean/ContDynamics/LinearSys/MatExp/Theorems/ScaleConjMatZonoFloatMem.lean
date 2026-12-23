module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.Basic
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ScaleConjMatZonoFloat
public import CORALean.ContSet.Interval.Real.Theorems.MemMat
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.OfEntryBoundsMatOuter

@[expose] public section

/-!
# The conjugate of every member lies in `MatExp.scaleConjMatZono`

The exact matrix zonotope with every entry times `sⱼ / sᵢ` lies between the rounded products, which
`Zonotope.ofEntryBoundsMat_outer` encloses, and the member's part in the error box follows.

## Inputs
* `s` – positive scales
* `M` – matrix zonotope
* `A` – member of the matrix zonotope

## Hypotheses
* `hs` – every scale is positive
* `hA` – `A` lies in the matrix zonotope

## Conclusion
* `S⁻¹ A S` lies in the scaled matrix zonotope
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix Pointwise FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of the conjugate. -/
private theorem aux_scaleConj_apply (s : Fin n → ℝ) (X : Mat ℝ n n) (i j : Fin n) :
    Real.MatExp.scaleConj s X i j = X i j * s j / s i := by
  rw [Real.MatExp.scaleConj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- The rounded entry on either side of an exact one. -/
private theorem aux_bounds {a b : 𝕋} {x : ℝ} {t u : 𝕋} (hu : 0 < toReal u) (ht : 0 < toReal t)
    (h : toReal a ≤ x ∧ x ≤ toReal b) : -- --- CONCL ---
    toReal (divDown (mulDown a t) u) ≤ x * toReal t / toReal u ∧
      x * toReal t / toReal u ≤ toReal (divUp (mulUp b t) u) := by -- --- PROOF ---
  constructor
  · refine (divDown_le_div _ _ hu).trans (div_le_div_of_nonneg_right ?_ hu.le)
    exact (mulDown_le_mul _ _).trans (mul_le_mul_of_nonneg_right h.1 ht.le)
  · refine (div_le_div_of_nonneg_right ?_ hu.le).trans (div_le_divUp _ _ hu)
    exact (mul_le_mul_of_nonneg_right h.2 ht.le).trans (mul_le_mulUp _ _)


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.scaleConj_mem_scaleConjMatZono {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i))
    (M : Zonotope (Mat 𝕋 n n)) {A : Mat ℝ n n} (hA : A ∈ M.toSet) : -- --- CONCL ---
    Real.MatExp.scaleConj (toRealVec s) A
      ∈ (MatExp.scaleConjMatZono s M).toSet := by -- --- PROOF ---
  obtain ⟨a, ⟨β, hβ, rfl⟩, e, he, rfl⟩ := hA
  rw [MatExp.scaleConjMatZono, Zonotope.materialiseMat_eq]
  -- the exact conjugates of the nominal part
  let R : CORALean.Real.Zonotope (Mat ℝ n n) := ⟨M.h,
    fun i j => toReal (M.c i j) * toReal (s j) / toReal (s i),
    fun k i j => toReal (M.G k i j) * toReal (s j) / toReal (s i)⟩
  refine Zonotope.ofEntryBoundsMat_outer R _
    (fun i j => aux_bounds (hs i) (hs j) ⟨le_rfl, le_rfl⟩)
    (fun k i j => aux_bounds (hs i) (hs j) ⟨le_rfl, le_rfl⟩)
    ⟨_, ⟨β, hβ, rfl⟩, fun i j => e i j * toReal (s j) / toReal (s i), ?_, ?_⟩
  · exact Real.Interval.mem_mat_iff.mpr fun i j =>
      aux_bounds (hs i) (hs j) (Real.Interval.mem_mat_iff.mp he i j)
  · ext i j
    rw [aux_scaleConj_apply]
    simp only [R, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
      add_div, Finset.sum_mul, Finset.sum_div, mul_assoc, mul_div_assoc]
    rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
