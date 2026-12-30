module

public import CORALean.ContSet.Ellipsoid.Float.Operations.CheckInsideRows
public import CORALean.ContSet.Ellipsoid.Real.Theorems.SupportFuncEq
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# An ellipsoid that passes the check lies in the halfspaces

## Inputs
* `tol` – tolerance on a row
* `Q` – shape matrix
* `q` – center
* `R` – the rows
* `E` – the ellipsoid
* `x` – a point of it

## Hypotheses
* `h` – the check passes
* `hQ` – `E` has the shape `Q`
* `hq` – `E` has the center `q`
* `hx` – `x` is in `E`

## Conclusion
* `x` satisfies every row up to `tol`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix
open CORALean.Real (dualVec apply_eq_dotProduct)

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.checkInsideRows_sound {tol : ℚ} {Q : Matrix (Fin n) (Fin n) ℚ} {q : Fin n → ℚ}
    {R : List ((Fin n → ℚ) × ℚ)} (h : Ellipsoid.checkInsideRows tol Q q R = true)
    (E : Real.Ellipsoid n) (hQ : E.Q = Q.map (Rat.castHom ℝ)) (hq : E.q = fun i => (q i : ℝ))
    (x : Vec ℝ n) (hx : x ∈ E.toSet) : -- --- CONCL ---
    ∀ r ∈ R, ∑ i, (r.1 i : ℝ) * x i ≤ r.2 + tol := by -- --- PROOF ---
  intro r hr
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hr
  simp only [Ellipsoid.checkInsideRows, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h ⟨m, hm⟩
  set a := R[m].1 with ha
  change 0 ≤ R[m].2 + tol - a ⬝ᵥ q at h0
  change a ⬝ᵥ Q.mulVec a ≤ (R[m].2 + tol - a ⬝ᵥ q) ^ 2 at h1
  -- the row as a linear functional, bounded by its support over the ellipsoid
  set c : Vec ℝ n →ₗ[ℝ] ℝ := ∑ i, (a i : ℝ) • LinearMap.proj i with hc
  have happ : ∀ y : Vec ℝ n, c y = ∑ i, (a i : ℝ) * y i := fun y => by
    simp [hc, LinearMap.sum_apply]
  -- its dual vector is the row
  have hd : dualVec c = fun i => (a i : ℝ) := by
    funext i
    rw [dualVec, happ]
    simp
  have hsup : c x ≤ (E.supportBound c).val := (E.supportBound c).le x hx
  have hval :
      (E.supportBound c).val = dualVec c ⬝ᵥ E.q + √(dualVec c ⬝ᵥ (E.Q *ᵥ dualVec c)) := by
    show c E.q + _ = _
    rw [apply_eq_dotProduct]
  -- the two terms of the support are the checked rationals
  have e1 : dualVec c ⬝ᵥ E.q = ((a ⬝ᵥ q : ℚ) : ℝ) := by
    rw [hd, hq]
    simp [dotProduct]
  have e2 : dualVec c ⬝ᵥ (E.Q *ᵥ dualVec c) = ((a ⬝ᵥ Q.mulVec a : ℚ) : ℝ) := by
    rw [hd, hQ]
    simp [dotProduct, Matrix.mulVec]
  have hroot : √(dualVec c ⬝ᵥ (E.Q *ᵥ dualVec c)) ≤
      ((R[m].2 + tol - a ⬝ᵥ q : ℚ) : ℝ) := by
    rw [e2]
    exact Real.sqrt_le_iff.mpr ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  rw [hval, e1, happ] at hsup
  push_cast at hsup hroot ⊢
  linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
