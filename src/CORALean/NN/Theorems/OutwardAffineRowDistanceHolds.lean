module

public import CORALean.Global.Float.SumTreeErrorUniv

@[expose] public section

/-!
# The computed distance of a property's row covers the rounding of its offset

The search on affine forms decides about a row of the property, the value `z` of an output row less
its offset `o`. It keeps the computed center `c₀ = c - o` and a distance `w₀` below its form, the
distance of the form's center plus a bound of the rounding of this difference. The row is at least
`c₀ - w₀ + A e`, as the bound of a node (`outwardAffineNode_le`) and of the root
(`outwardAffineRoot_le`) ask for.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `n` – number of factors
* `A` – coefficients of the row
* `e` – factors
* `c` – center of the row
* `o` – offset of the property
* `b` – distance of the row below its form
* `z` – exact value of the row before the offset
* `c₀` – computed center less the offset
* `M` – computed sum of the sizes
* `e₁` – computed error of this difference
* `g` – computed sum of the distance and this error
* `e₂` – computed error of that addition
* `w₀` – computed distance

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `u0` – the relative error is small
* `hb` – the distance below is not negative
* `hz` – the row is at least its form less this distance
* `hc₀` – `c₀` is rounded
* `hM` – `M` is rounded
* `he₁` – `e₁` is `12 u M + 8 η`, up to its own rounding and a flush to zero
* `hg` – `g` is rounded
* `he₂` – `e₂` is `12 u g + 8 η`, up to its own rounding and a flush to zero
* `hw₀` – `w₀` is rounded

## Conclusion
* the row less the offset is at least the computed center less the computed distance plus `A e`,
  and the distance is not negative
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The raise of a sum of two sizes, its two additions rounded, is at least the exact sum. -/
private theorem aux_raise {u η S g e r : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (u0 : u ≤ 1 / 9216)
    (hS : 0 ≤ S) (hg : |g - S| ≤ u * |S| + η)
    (he : 1023 / 1024 * (2 * 6 * u * g + 4 * 2 * η) - η ≤ e)
    (hr : |r - (g + e)| ≤ u * |g + e| + η) : -- --- CONCL ---
    S ≤ r := by -- --- PROOF ---
  have uS := mul_nonneg hu hS
  have uη := mul_le_mul_of_nonneg_right u0 hη
  rw [abs_of_nonneg hS] at hg
  have g0 := abs_le.1 hg
  have uuS := mul_le_mul_of_nonneg_right u0 uS
  have uS' := mul_le_mul_of_nonneg_right u0 hS
  have gl : -(2 * η) ≤ g := by linarith only [g0.1, uS, uS', hS, hη]
  have k := mul_le_mul_of_nonneg_left gl hu
  have T : g + 1023 / 1024 * (2 * 6 * u * g) + 6 * η ≤ g + e := by
    linarith only [he, hη]
  have T0 : 0 ≤ g + e := by linarith only [T, gl, k, uη, hη]
  rw [abs_of_nonneg T0] at hr
  have m := mul_le_mul_of_nonneg_left T (by linarith only [u0] : 0 ≤ 1 - u)
  -- the factor of the raise, and what it gains over the rounding of the sum
  obtain ⟨f, hf⟩ : ∃ f, f = (1 - u) * (1 + 1023 / 1024 * (2 * 6 * u)) := ⟨_, rfl⟩
  have uu := mul_le_mul_of_nonneg_right u0 hu
  have f1 : 1 + 2 * u ≤ f := by rw [hf]; linarith only [uu, hu]
  have f2 : f ≤ 101 / 100 := by rw [hf]; linarith only [u0, hu, mul_nonneg hu hu]
  have a := mul_le_mul_of_nonneg_left (show S - u * S - η ≤ g by linarith only [g0.1])
    (by linarith only [f1, hu] : 0 ≤ f)
  have b := mul_le_mul_of_nonneg_right f1 (show 0 ≤ S - u * S by linarith only [uS', hS, hu])
  have c := mul_le_mul_of_nonneg_right f2 hη
  have d : f * g = (1 - u) * (g + 1023 / 1024 * (2 * 6 * u * g)) := by rw [hf]; ring
  linarith only [(abs_le.1 hr).1, m, a, b, c, d, uS, uuS, uη, hη]


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardAffineRowDistance_holds {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (u0 : u ≤ 1 / 9216)
    {n : ℕ} {A e : Fin n → ℝ} {c o b z c₀ M e₁ g e₂ w₀ : ℝ} (hb : 0 ≤ b)
    (hz : (∑ i, A i * e i) + c - b ≤ z) (hc₀ : |c₀ - (c - o)| ≤ u * |c - o| + η)
    (hM : |M - (|c| + |o|)| ≤ u * |(|c| + |o|)| + η)
    (he₁ : 1023 / 1024 * (2 * 6 * u * M + 4 * 2 * η) - η ≤ e₁)
    (hg : |g - (b + e₁)| ≤ u * |b + e₁| + η)
    (he₂ : 1023 / 1024 * (2 * 6 * u * g + 4 * 2 * η) - η ≤ e₂)
    (hw₀ : |w₀ - (g + e₂)| ≤ u * |g + e₂| + η) : -- --- CONCL ---
    c₀ - w₀ + ∑ i, A i * e i ≤ z - o ∧ 0 ≤ w₀ := by -- --- PROOF ---
  have Y0 : 0 ≤ |c| + |o| := add_nonneg (abs_nonneg c) (abs_nonneg o)
  have uY := mul_nonneg hu Y0
  -- the first error pays for the rounding of the difference
  have pays : u * (|c| + |o|) + η ≤ e₁ := by
    rw [abs_of_nonneg Y0] at hM
    have k := mul_le_mul_of_nonneg_right u0 Y0
    have m : 1 / 2 * (|c| + |o|) - η ≤ M := by linarith only [(abs_le.1 hM).1, k, Y0]
    have m1 := mul_le_mul_of_nonneg_left m hu
    have uη := mul_le_mul_of_nonneg_right u0 hη
    linarith only [he₁, m1, uη, uY, hη]
  have diff : |c₀ - (c - o)| ≤ u * (|c| + |o|) + η :=
    hc₀.trans (add_le_add_left (mul_le_mul_of_nonneg_left (abs_sub c o) hu) _)
  -- the raise covers the exact sum
  have e0 : 0 ≤ e₁ := by linarith only [pays, uY, hη]
  have key := aux_raise hu hη u0 (add_nonneg hb e0) hg he₂ hw₀
  exact ⟨by linarith only [key, pays, (abs_le.1 diff).2, hz], by linarith only [key, hb, e0]⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
