module

public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_ZonotopeHalfWidth
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# A box as a zonotope of its midpoint and half-width: `zonotopeHalfWidth_contains`

The box lies in `Interval.zonotopeHalfWidth`. A point above `c - r` is a point of the generators,
`c + rᵢ βᵢ`; a point below it is `c - r` plus a negative error, which the lower end of the error
box, the center's rounding gap, pays for.

## Inputs
* `I` – interval

## Hypotheses
* none

## Conclusion
* the box is contained in the zonotope
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- `I ⊆ I.zonotopeHalfWidth`. -/
theorem Interval.zonotopeHalfWidth_contains (I : Interval (Vec 𝕋 n)) : -- --- CONCL ---
    I.toSet ⊆ I.zonotopeHalfWidth.toSet := by -- --- PROOF ---
  intro x hx
  -- the center, the radius and the center rounded down, as reals
  set c : Vec ℝ n := fun i => toReal (I.center i) with hc
  set r : Vec ℝ n := fun i => toReal (I.radius i) with hr
  have hlo : ∀ i, toReal (I.inf i) ≤ x i := fun i => (hx i).1
  have hhi : ∀ i, x i ≤ toReal (I.sup i) := fun i => (hx i).2
  -- the center is above the midpoint, the radius above the half-width
  have hcU : ∀ i, toReal (I.inf i) + toReal (I.sup i) ≤ 2 * c i := fun i => by
    have := add_le_addUp (I.inf i) (I.sup i)
    have := le_halfUp (addUp (I.inf i) (I.sup i))
    simp only [hc, Interval.center]
    linarith
  have hrU : ∀ i, toReal (I.sup i) - toReal (I.inf i) ≤ 2 * r i := fun i => by
    have := sub_le_subUp (I.sup i) (I.inf i)
    simp only [hr, Interval.radius, toReal_half]
    linarith
  have hcD : ∀ i, toReal (half (addDown (I.inf i) (I.sup i)))
      ≤ (toReal (I.inf i) + toReal (I.sup i)) / 2 := fun i => by
    rw [toReal_half]
    linarith [addDown_le_add (I.inf i) (I.sup i)]
  have hr0 : ∀ i, 0 ≤ r i := fun i => by linarith [hrU i, hlo i, hhi i]
  -- the error: what lies below `c - r`
  set e : Vec ℝ n := fun i => min 0 (x i - (c i - r i)) with he
  set z : Vec ℝ n := fun i => x i - e i with hz
  have hzlo : ∀ i, c i - r i ≤ z i := fun i => by
    simp only [hz, he]
    rcases le_total 0 (x i - (c i - r i)) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hzhi : ∀ i, z i ≤ c i + r i := fun i => by
    simp only [hz, he]
    rcases le_total 0 (x i - (c i - r i)) with h | h
    · rw [min_eq_left h]; linarith [hhi i, hcU i, hrU i]
    · rw [min_eq_right h]; linarith [hr0 i]
  refine ⟨z, Zonotope.mem_nominalSet_iff.mpr ⟨fun i => if r i = 0 then 0 else (z i - c i) / r i,
    fun i => ?_, fun i => ?_⟩, e, fun i => ⟨?_, ?_⟩, ?_⟩
  · -- the coefficients are at most 1
    by_cases h0 : r i = 0
    · simp [h0]
    · have hpos : 0 < r i := lt_of_le_of_ne (hr0 i) (Ne.symm h0)
      simp only [if_neg h0]
      rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
      constructor <;> linarith [hzlo i, hzhi i]
  · -- only the diagonal generator reaches coordinate `i`
    show z i = toReal (I.center i)
      + ∑ j, toReal (diagonalBlock I.radius j i) * (if r j = 0 then 0 else (z j - c j) / r j)
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [diagonalBlock, hj, toReal_zero])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp only [diagonalBlock, if_true]
    change z i = c i + r i * _
    by_cases h0 : r i = 0
    · rw [if_pos h0, mul_zero, add_zero]
      have := hzlo i
      have := hzhi i
      simp only [h0, sub_zero, add_zero] at *
      linarith
    · rw [if_neg h0, mul_div_cancel₀ _ h0]
      ring
  · -- the error is above the center's rounding gap
    show toReal (subDown (half (addDown (I.inf i) (I.sup i))) (I.center i)) ≤ e i
    have h1 := subDown_le_sub (half (addDown (I.inf i) (I.sup i))) (I.center i)
    have h2 := hcD i
    simp only [he]
    rcases le_total 0 (x i - (c i - r i)) with h | h
    · rw [min_eq_left h]; linarith [hcU i]
    · rw [min_eq_right h]; linarith [hlo i, hrU i]
  · show e i ≤ toReal (zero : 𝕋)
    rw [toReal_zero]
    exact min_le_left _ _
  · funext i
    simp [hz]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
