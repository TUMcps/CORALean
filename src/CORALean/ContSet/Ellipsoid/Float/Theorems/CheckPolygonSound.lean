module

public import CORALean.ContSet.Ellipsoid.Float.Operations.Basic
public import CORALean.ContSet.Ellipsoid.Float.Theorems.CheckQuadFormSound
public import Mathlib.Analysis.Convex.Hull
public import CORALean.ContSet.Ellipsoid.Real.Theorems.MemToSetIffDot
public import CORALean.ContSet.Ellipsoid.Real.Theorems.OfShapeEq
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Boundary points that pass the check give an inner polygon

## Inputs
* `tol` – tolerance
* `Q` – the shape matrix
* `q` – the center
* `V` – witness directions, one family

## Hypotheses
* `h` – the check passes
* `hQ` – `Q` is positive semi-definite

## Conclusion
* the convex hull of the points lies in the ellipsoid of shape `(1 + tol) / (1 - tol) · Q`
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

theorem Ellipsoid.checkPolygon_sound {tol : ℚ} {Q : Matrix (Fin n) (Fin n) ℚ} {q : Fin n → ℚ}
    {V : List (Fin n → ℚ)} (h : Ellipsoid.checkPolygon tol Q q V = true)
    (hQ : (Q.map (Rat.cast : ℚ → ℝ)).PosSemidef) : -- --- CONCL ---
    convexHull ℝ {x : Fin n → ℝ | ∃ v ∈ V, x = fun i => (v i : ℝ)} ⊆
      (Real.Ellipsoid.ofShape ((((1 + tol) / (1 - tol) : ℚ) : ℝ) • Q.map (Rat.cast : ℚ → ℝ))
        fun i => (q i : ℝ)).toSet := by -- --- PROOF ---
  simp only [Ellipsoid.checkPolygon, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht0, ht1⟩, -⟩, h⟩ := h
  set s : ℚ := (1 + tol) / (1 - tol) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
  have hsr : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs0
  have hsQ := hQ.smul hsr
  rw [Real.Ellipsoid.ofShape_eq hsQ]
  set E : Real.Ellipsoid n := ⟨(s : ℝ) • Q.map (Rat.cast : ℚ → ℝ), fun i => (q i : ℝ), hsQ⟩ with hE
  -- the set is convex
  have hconv : Convex ℝ E.toSet := by
    intro x hx y hy a b ha hb hab
    rw [Real.Ellipsoid.mem_toSet_iff_dot] at hx hy ⊢
    intro l
    have e : a • x + b • y - E.q = a • (x - E.q) + b • (y - E.q) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [e, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hx l) ha)
      (mul_le_mul_of_nonneg_left (hy l) hb)).trans_eq ?_
    rw [← add_mul, hab, one_mul]
  refine convexHull_min ?_ hconv
  rintro x ⟨v, hv, rfl⟩
  obtain ⟨y, hQy, hclose, hcs, -⟩ :=
    Ellipsoid.checkQuadForm_sound (List.all_eq_true.mp h v hv)
  -- the form of the point is at most the factor
  have hps : (v - q) ⬝ᵥ y ≤ s := by
    rw [hs, le_div_iff₀ (by linarith)]
    have h1 := (abs_le.mp hclose).1
    have h2 := (abs_le.mp hclose).2
    rcases le_total 0 ((v - q) ⬝ᵥ y) with h0 | h0
    · rw [abs_of_nonneg h0] at h1 h2
      nlinarith
    · nlinarith
  -- the point lies in the scaled ellipsoid
  have hpsr : ((((v - q) ⬝ᵥ y : ℚ)) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hps
  rw [Real.Ellipsoid.mem_toSet_iff_dot]
  intro l
  have hd : ((fun i => (v i : ℝ)) - E.q) = fun i => (((v - q) i : ℚ) : ℝ) := by
    funext i
    simp [hE]
  rw [hd]
  refine Real.abs_le_sqrt ((hcs l).trans ?_)
  have h0 : 0 ≤ l ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ l) := by
    simpa using hQ.dotProduct_mulVec_nonneg l
  refine (mul_le_mul_of_nonneg_right hpsr h0).trans_eq ?_
  rw [hE]
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
