module

public import CORALean.ContSet.Zonotope.Float.Operations.HausdorffDistBoxOptSq
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# `hausdorffDistBoxOptSq` bounds the distance from the box to the zonotope

Every point of the box of the zonotope is within twice the root of the value of a point of the
zonotope: the factor of generator `k` mixes the signs `sign (G k i) β i` with the weights
`(G k i)² / ‖G k‖²`. The zonotope lies in the box, so twice the root bounds the Hausdorff distance.

## Inputs
* `Z` – zonotope
* `x` – point

## Hypotheses
* `hx` – `x` lies in the box of `Z`, `|x i - c i| ≤ Σₖ |G k i|`

## Conclusion
* a point of the zonotope is within the squared distance `4 * value`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A point of the box in the coordinates of its half widths. -/
private theorem aux_coords (Z : Zonotope (Vec 𝕋 n)) (x : Vec ℝ n)
    (hx : ∀ i, |x i - toReal (Z.c i)| ≤ ∑ k, |toReal (Z.G k i)|) : -- --- CONCL ---
    ∃ β : Vec ℝ n, (∀ i, |β i| ≤ 1) ∧
      ∀ i, x i - toReal (Z.c i) = ∑ k, |toReal (Z.G k i)| * β i := by -- --- PROOF ---
  refine ⟨fun i => (x i - toReal (Z.c i)) / ∑ k, |toReal (Z.G k i)|, fun i => ?_, fun i => ?_⟩
  · have h0 : 0 ≤ ∑ k, |toReal (Z.G k i)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [abs_div, abs_of_nonneg h0]
    exact div_le_one_of_le₀ (hx i) h0
  · rw [← Finset.sum_mul]
    by_cases h : ∑ k, |toReal (Z.G k i)| = 0
    · have := hx i
      rw [h] at this ⊢
      simpa using abs_nonpos_iff.mp this
    · field_simp

/-- `g` times its sign is its magnitude, and a sign is at most one. -/
private theorem aux_sign (g : ℝ) : g * Real.sign g = |g| ∧ |Real.sign g| ≤ 1 := by
  rcases lt_trichotomy g 0 with h | h | h
  · simp [Real.sign_of_neg h, abs_of_neg h]
  · simp [h]
  · simp [Real.sign_of_pos h, abs_of_pos h]

/-- Coordinatewise deviations of at most `2 w i` add up to four times the squares of `w`. -/
private theorem aux_finish (d : Vec ℝ n) (w : Vec 𝕋 n)
    (h : ∀ i, |d i| ≤ 2 * toReal (w i)) : -- --- CONCL ---
    ∑ i, d i ^ 2 ≤ 4 * toReal (sqSumUp w) := by -- --- PROOF ---
  have hw : ∀ i, |d i / 2| ≤ toReal (w i) := fun i => by
    rw [abs_div, abs_two]
    linarith [h i]
  have := sq_sum_le_sqSumUp hw
  simp only [div_pow, ← Finset.sum_div] at this
  linarith

/-- The deviation of one generator in coordinate `j` is at most `2 |g j| (1 - (g j)² / L)`. -/
private theorem aux_dev (g β : Vec ℝ n) (hβ : ∀ i, |β i| ≤ 1) (j : Fin n) {L : ℝ}
    (hL : L = ∑ i, g i ^ 2) : -- --- CONCL ---
    |(|g j| * β j - g j * ∑ i, g i ^ 2 / L * (β i * Real.sign (g i)))| ≤
      2 * (|g j| * (1 - g j ^ 2 / L)) := by -- --- PROOF ---
  by_cases h0 : L = 0
  · have : g j = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (g i)).mp
        (hL ▸ h0) j (Finset.mem_univ j)
      simpa using this
    simp [this]
  have hpos : 0 < L := lt_of_le_of_ne (hL ▸ Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm h0)
  -- the weights of the other coordinates add up to the rest of the weight of `j`
  have hsum : ∑ i ∈ Finset.univ.erase j, g i ^ 2 / L = 1 - g j ^ 2 / L := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), ← Finset.sum_div, ← hL, div_self h0]
  have hq : 0 ≤ 1 - g j ^ 2 / L := hsum ▸ Finset.sum_nonneg fun i _ => by positivity
  have hsplit : |g j| * β j - g j * ∑ i, g i ^ 2 / L * (β i * Real.sign (g i))
      = |g j| * β j * (1 - g j ^ 2 / L)
        - g j * ∑ i ∈ Finset.univ.erase j, g i ^ 2 / L * (β i * Real.sign (g i)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← (aux_sign (g j)).1]
    ring
  have hrest : |∑ i ∈ Finset.univ.erase j, g i ^ 2 / L * (β i * Real.sign (g i))|
      ≤ 1 - g j ^ 2 / L := by
    rw [← hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ g i ^ 2 / L), abs_mul]
    exact mul_le_of_le_one_right (by positivity)
      (mul_le_one₀ (hβ i) (abs_nonneg _) (aux_sign _).2)
  -- the own coordinate, then the others
  rw [hsplit, two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (hβ j)) hq
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hrest (abs_nonneg _)


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.hausdorffDistBoxOptSq_ge (Z : Zonotope (Vec 𝕋 n)) (x : Vec ℝ n)
    (hx : ∀ i, |x i - toReal (Z.c i)| ≤ ∑ k, |toReal (Z.G k i)|) : -- --- CONCL ---
    ∃ γ : Fin Z.h → ℝ, (∀ k, |γ k| ≤ 1) ∧
      ∑ i, (x i - (toReal (Z.c i) + ∑ k, toReal (Z.G k i) * γ k)) ^ 2 ≤
        4 * toReal Z.hausdorffDistBoxOptSq := by -- --- PROOF ---
  obtain ⟨β, hβ, hxβ⟩ := aux_coords Z x hx
  set L : Fin Z.h → ℝ := fun k => ∑ i, toReal (Z.G k i) ^ 2 with hL
  have hL0 : ∀ k, 0 ≤ L k := fun k => Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨fun k => ∑ i, toReal (Z.G k i) ^ 2 / L k * (β i * Real.sign (toReal (Z.G k i))),
    fun k => ?_, ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun i => toReal (Z.G k i) ^ 2 / L k) fun i _ => ?_).trans ?_
    · have := hL0 k
      rw [abs_mul, abs_of_nonneg (by positivity), abs_mul]
      exact mul_le_of_le_one_right (by positivity)
        (mul_le_one₀ (hβ i) (abs_nonneg _) (aux_sign _).2)
    · rw [← Finset.sum_div]
      exact div_self_le_one _
  -- coordinate by coordinate, generator by generator
  refine aux_finish _ _ fun j => ?_
  rw [← sub_sub, hxβ j, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => aux_dev (fun i => toReal (Z.G k i)) β hβ j rfl).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_le_sumUp _))
    zero_le_two
  -- the computed term is above the exact one, `0` for a zero generator
  have hlen : L k ≤ toReal (sqSumUp fun i => Z.G k i) :=
    (Finset.sum_le_sum fun i _ => (pow_two (toReal (Z.G k i))).le.trans
      (mul_le_mulUp _ _)).trans (sum_le_sumUp _)
  -- a zero generator, then a positive length
  dsimp only
  by_cases h0 : L k = 0
  · have : toReal (Z.G k j) = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (toReal (Z.G k i))).mp
        h0 j (Finset.mem_univ j)
      simpa using this
    split_ifs
    · simp [this, toReal_zero]
    · refine le_trans ?_ (mul_le_mulUp _ _)
      simp [this, toReal_absolute]
  -- every operation of the term is rounded towards a larger value
  have hpos : 0 < L k := lt_of_le_of_ne (hL0 k) (Ne.symm h0)
  split_ifs with h
  · exact absurd (hlen.trans ((toReal_le_of_le h).trans toReal_zero.le)) (not_le.mpr hpos)
  refine le_trans ?_ (mul_le_mulUp _ _)
  rw [toReal_absolute]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (add_le_addUp _ _)) (abs_nonneg _)
  rw [toReal_neg, toReal_one]
  have hq : toReal (divDown (mulDown (Z.G k j) (Z.G k j)) (sqSumUp fun i => Z.G k i))
      ≤ toReal (Z.G k j) ^ 2 / L k := by
    refine (divDown_le_div _ _ (hpos.trans_le hlen)).trans ?_
    refine (div_le_div_of_nonneg_right ((mulDown_le_mul _ _).trans (pow_two _).ge)
      (hpos.trans_le hlen).le).trans ?_
    exact div_le_div_of_nonneg_left (sq_nonneg _) hpos hlen
  linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
