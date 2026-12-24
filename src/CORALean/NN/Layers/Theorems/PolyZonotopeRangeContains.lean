module

public import CORALean.NN.Layers.Operations.PolyZonotopeRange
public import CORALean.ContSet.PolyZonotope.Float.Theorems.AbsLeErrorBound
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.PolyZonotope.Real.Theorems.AbsMonomialLeOne

@[expose] public section

/-!
# The range of a polynomial zonotope contains it

## Inputs
* `pZ` – polynomial zonotope

## Hypotheses
* none

## Conclusion
* every point of `pZ` lies in `pZ.range`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A monomial of even exponents lies in `[0, 1]`: half a generator, moved by at most half. -/
private theorem PolyZonotope.aux_even {p h : ℕ} (E : Fin p → Fin h → ℕ) {a : Fin p → ℝ}
    (ha : ∀ k, |a k| ≤ 1) (l : Fin h) (he : ∀ k, E k l % 2 = 0) : -- --- CONCL ---
    |Real.PolyZonotope.monomial E a l - 1 / 2| ≤ 1 / 2 := by -- --- PROOF ---
  have h0 : 0 ≤ Real.PolyZonotope.monomial E a l :=
    Finset.prod_nonneg fun k _ => (Nat.even_iff.mpr (he k)).pow_nonneg (a k)
  have h1 := (abs_le.mp (Real.PolyZonotope.abs_monomial_le_one E ha l)).2
  rw [abs_le]
  constructor <;> linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.range_contains (pZ : PolyZonotope (Vec 𝕋 n)) : -- --- CONCL ---
    pZ.toSet ⊆ pZ.range.toSet := by -- --- PROOF ---
  rintro _ ⟨z, hzmem, e, he, rfl⟩ i
  obtain ⟨a, β, ha, hβ, hz⟩ := PolyZonotope.mem_nominalSet_iff.mp hzmem
  have herr : |e i| ≤ toReal (PolyZonotope.errorBound pZ.I_error i) :=
    PolyZonotope.abs_le_errorBound (I := pZ.I_error) he i
  have hind := abs_sum_le_radius (d := fun i j => pZ.GI j i) (Δ := fun i j => toReal (pZ.GI j i))
    (fun _ _ => le_refl _) hβ i
  -- the parts of the dependent generators
  set m := fun l => Real.PolyZonotope.monomial pZ.E a l with hm
  set even : Fin pZ.h → Bool := fun l => decide (∀ k, pZ.E k l % 2 = 0) with heven
  set shift : Fin pZ.h → 𝕋 := fun l => if even l then pZ.G l i else zero with hshift
  set onEven : Fin pZ.h → 𝕋 := fun l => if even l then absolute (pZ.G l i) else zero with hon
  set onOdd : Fin pZ.h → 𝕋 := fun l => if even l then zero else absolute (pZ.G l i) with hoff
  -- the dependent part is the shift and a rest within the reach
  have hsplit : ∑ l, toReal (pZ.G l i) * m l = (∑ l, toReal (shift l)) / 2 +
      ∑ l, (toReal (pZ.G l i) * m l - toReal (shift l) / 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_div]
    ring
  have hrest : |∑ l, (toReal (pZ.G l i) * m l - toReal (shift l) / 2)| ≤
      (∑ l, toReal (onEven l)) / 2 + ∑ l, toReal (onOdd l) := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    simp only [hshift, hon, hoff]
    by_cases h : even l = true
    · have h2 := PolyZonotope.aux_even pZ.E ha l (of_decide_eq_true h)
      simp only [h, if_true, toReal_absolute, toReal_zero, add_zero]
      rw [show toReal (pZ.G l i) * m l - toReal (pZ.G l i) / 2
        = toReal (pZ.G l i) * (m l - 1 / 2) by ring, abs_mul]
      have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (toReal (pZ.G l i)))
      linarith
    · simp only [h, Bool.false_eq_true, if_false, toReal_absolute, toReal_zero, zero_div, sub_zero,
        zero_add, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Real.PolyZonotope.abs_monomial_le_one pZ.E ha l)
  -- the rounded sums lie outside of the exact ones
  have hlo := sumDown_le_sum shift
  have hhi := sum_le_sumUp shift
  have hreach : (∑ l, toReal (onEven l)) / 2 + ∑ l, toReal (onOdd l) ≤
      toReal (addUp (half (sumUp onEven)) (sumUp onOdd)) := by
    refine le_trans ?_ (add_le_addUp _ _)
    rw [toReal_half]
    have h1 := sum_le_sumUp onEven
    have h2 := sum_le_sumUp onOdd
    linarith
  have hdep := hrest.trans hreach
  -- the point as the center, the shift, the rest and the independent part
  have hzi : z i = toReal (pZ.c i) + (∑ l, toReal (pZ.G l i) * m l)
      + ∑ j, toReal (pZ.GI j i) * β j := hz i
  rw [hsplit] at hzi
  set reach := addUp (half (sumUp onEven)) (sumUp onOdd)
  set rGI := radius fun i j => pZ.GI j i
  -- each face on its own, every rounding going away from the set
  constructor
  · set c := addDown (pZ.c i) (half (sumDown shift)) with hc
    have h0 := addDown_le_add (pZ.c i) (half (sumDown shift))
    rw [toReal_half, ← hc] at h0
    have h1 := subDown_le_sub (subDown (subDown c reach) (rGI i))
      (PolyZonotope.errorBound pZ.I_error i)
    have h2 := subDown_le_sub (subDown c reach) (rGI i)
    have h3 := subDown_le_sub c reach
    show toReal (subDown (subDown (subDown c reach) (rGI i))
      (PolyZonotope.errorBound pZ.I_error i)) ≤ z i + e i
    linarith [neg_le_of_abs_le hdep, neg_le_of_abs_le hind, neg_le_of_abs_le herr]
  · -- the upper face, the center and its shift rounded up
    set c := addUp (pZ.c i) (half (sumUp shift)) with hc
    have h0 := add_le_addUp (pZ.c i) (half (sumUp shift))
    rw [toReal_half, ← hc] at h0
    have h1 := add_le_addUp (addUp (addUp c reach) (rGI i))
      (PolyZonotope.errorBound pZ.I_error i)
    have h2 := add_le_addUp (addUp c reach) (rGI i)
    have h3 := add_le_addUp c reach
    show z i + e i ≤ toReal (addUp (addUp (addUp c reach) (rGI i))
      (PolyZonotope.errorBound pZ.I_error i))
    linarith [le_of_abs_le hdep, le_of_abs_le hind, le_of_abs_le herr]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
