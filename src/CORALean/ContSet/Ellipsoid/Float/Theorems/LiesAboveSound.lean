module

public import CORALean.ContSet.Ellipsoid.Float.Operations.LiesAbove
public import CORALean.ContSet.Ellipsoid.Real.Theorems.MemToSetIffDot
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# An ellipsoid that is proved to lie above a value does

## Inputs
* `Q` – the shape matrix of the ellipsoid
* `q` – its center
* `a` – the direction
* `lo` – the bound from below along `a`
* `E` – the ellipsoid
* `x` – a point

## Hypotheses
* `hQ` – `Q` is the shape matrix of `E`
* `hq` – `q` is its center
* `h` – the answer is `true`
* `hx` – the point lies in the ellipsoid

## Conclusion
* its value along the direction is at least `lo`
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.liesAbove_sound {Q : Matrix (Fin n) (Fin n) ℚ} {q a : Fin n → ℚ} {lo : ℚ}
    {E : Real.Ellipsoid n} (hQ : E.Q = Q.map (Rat.cast : ℚ → ℝ))
    (hq : E.q = fun i => (q i : ℝ)) (h : Ellipsoid.liesAbove Q q a lo = true)
    {x : Fin n → ℝ} (hx : x ∈ E.toSet) : -- --- CONCL ---
    (lo : ℝ) ≤ ∑ i, (a i : ℝ) * x i := by -- --- PROOF ---
  simp only [Ellipsoid.liesAbove, Bool.and_eq_true, decide_eq_true_eq] at h
  have h0 := (Rat.cast_le (K := ℝ)).mpr h.1
  have h1 := (Rat.cast_le (K := ℝ)).mpr h.2
  push_cast at h0 h1
  -- the distance from the center along the direction
  have hd := (Real.Ellipsoid.mem_toSet_iff_dot E x).mp hx fun k => (a k : ℝ)
  have hr := hd.trans (Real.sqrt_le_iff.mpr ⟨h0, by
    simpa [hQ, dotProduct, mulVec, Finset.mul_sum, mul_assoc] using h1⟩)
  have hs : (fun k => (a k : ℝ)) ⬝ᵥ (x - E.q) = ∑ i, (a i : ℝ) * x i - ∑ i, (a i : ℝ) * q i := by
    simp [dotProduct, hq, mul_sub, Finset.sum_sub_distrib]
  rw [hs] at hr
  linarith [(abs_le.mp hr).1]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
