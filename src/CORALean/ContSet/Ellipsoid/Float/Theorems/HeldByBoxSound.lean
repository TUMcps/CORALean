module

public import CORALean.ContSet.Ellipsoid.Float.Operations.HeldByBox
public import CORALean.ContSet.Ellipsoid.Real.Theorems.MemToSetIffDot

@[expose] public section

/-!
# A parallelotope that is proved to hold an ellipsoid holds it

## Inputs
* `Q` – the shape matrix of the ellipsoid
* `G` – the generators of the parallelotope, one per column
* `W` – the inverse of `G`
* `E` – the ellipsoid
* `x` – a point

## Hypotheses
* `hE` – `Q` is the shape matrix of `E`
* `h` – the answer is `true`
* `hx` – the point lies in the ellipsoid

## Conclusion
* the point is the center plus the generators with factors of at most one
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

theorem Ellipsoid.heldByBox_sound {Q G W : Matrix (Fin n) (Fin n) ℚ} {E : Real.Ellipsoid n}
    (hE : E.Q = Q.map (Rat.cast : ℚ → ℝ)) (h : Ellipsoid.heldByBox Q G W = true)
    {x : Fin n → ℝ} (hx : x ∈ E.toSet) : -- --- CONCL ---
    ∃ y : Fin n → ℝ, (∀ j, |y j| ≤ 1) ∧
      ∀ i, x i = E.q i + ∑ j, (G i j : ℝ) * y j := by -- --- PROOF ---
  simp only [Ellipsoid.heldByBox, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hinv, hbox⟩ := h
  refine ⟨fun j => ∑ k, (W j k : ℝ) * (x k - E.q k), fun j => ?_, fun i => ?_⟩
  · -- the largest value of the factor over the ellipsoid
    refine ((Real.Ellipsoid.mem_toSet_iff_dot E x).mp hx fun k => (W j k : ℝ)).trans ?_
    refine Real.sqrt_le_one.mpr ?_
    have := (Rat.cast_le (K := ℝ)).mpr (hbox j)
    push_cast at this
    simpa [hE, dotProduct, mulVec, Finset.mul_sum, mul_assoc] using this
  · -- the generators undo the inverse
    have he : ∑ j, (G i j : ℝ) * ∑ k, (W j k : ℝ) * (x k - E.q k) =
        ∑ k, (∑ j, (G i j : ℝ) * W j k) * (x k - E.q k) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have hc : ∀ k, ∑ j, (G i j : ℝ) * W j k = if i = k then 1 else 0 := fun k => by
      have := congrArg (Rat.cast : ℚ → ℝ) (hinv i k)
      push_cast [apply_ite (Rat.cast : ℚ → ℝ)] at this
      exact this
    rw [he]
    simp [hc]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
