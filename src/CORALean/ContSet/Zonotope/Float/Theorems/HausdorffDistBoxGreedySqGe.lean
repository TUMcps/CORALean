module

public import CORALean.ContSet.Zonotope.Float.Operations.HausdorffDistBoxGreedySq
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# `hausdorffDistBoxGreedySq` bounds the distance from the box to the zonotope

Every point of the box of the zonotope is within twice the root of the value of a point of the
zonotope: the factor of a generator follows the coordinate that was dropped from it. The zonotope
lies in the box, so twice the root bounds the Hausdorff distance of the two.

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


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.hausdorffDistBoxGreedySq_ge (Z : Zonotope (Vec 𝕋 n)) (x : Vec ℝ n)
    (hx : ∀ i, |x i - toReal (Z.c i)| ≤ ∑ k, |toReal (Z.G k i)|) : -- --- CONCL ---
    ∃ γ : Fin Z.h → ℝ, (∀ k, |γ k| ≤ 1) ∧
      ∑ i, (x i - (toReal (Z.c i) + ∑ k, toReal (Z.G k i) * γ k)) ^ 2 ≤
        4 * toReal Z.hausdorffDistBoxGreedySq := by -- --- PROOF ---
  obtain ⟨β, hβ, hxβ⟩ := aux_coords Z x hx
  -- the dropped coordinate of every generator, whichever it is
  unfold Zonotope.hausdorffDistBoxGreedySq
  extract_lets top
  set γ : Fin Z.h → ℝ := fun k => (top k).elim 0 fun t => β t * Real.sign (toReal (Z.G k t))
    with hγ
  have hγ1 : ∀ k, |γ k| ≤ 1 := fun k => by
    simp only [hγ]
    cases top k with
    | none => simp
    | some t =>
      simp only [Option.elim_some, abs_mul]
      exact mul_le_one₀ (hβ t) (abs_nonneg _) (aux_sign _).2
  refine ⟨γ, hγ1, aux_finish _ _ fun i => ?_⟩
  -- one generator: it cancels in the dropped coordinate and deviates twice elsewhere
  have hterm : ∀ k, |(|toReal (Z.G k i)| * β i - toReal (Z.G k i) * γ k)| ≤
      2 * toReal (if top k = some i then zero else absolute (Z.G k i)) := by
    intro k
    split_ifs with h
    · have : toReal (Z.G k i) * γ k = |toReal (Z.G k i)| * β i := by
        simp only [hγ, h, Option.elim_some]
        rw [← (aux_sign (toReal (Z.G k i))).1]
        ring
      simp [this, toReal_zero]
    · rw [toReal_absolute, two_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hβ i)
      · rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hγ1 k)
  rw [← sub_sub, hxβ i, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hterm k).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sumUp _) zero_le_two

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
