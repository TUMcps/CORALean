module

public import CORALean.ContSet.Zonotope.Float.Operations.RepresentsaInterval
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSetOfAxes

@[expose] public section

/-!
# A `true` from `Zonotope.representsaInterval` proves the set a box

The bounds are the center less and plus the radius of the row, moved by the ends of the error box. A
point between them splits into a nominal point (`Zonotope.mem_nominalSet_of_axes`) and an error. An
empty error box makes the set empty, which is the box of crossed bounds.

## Inputs
* `Z` – float zonotope

## Hypotheses
* `h` – test returns true

## Conclusion
* the set is all points between two bounds
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A number between `a - r` and `b + r` is one of `[-r, r]` and one of `[a, b]`. -/
private theorem aux_split {a b r t : ℝ} (hab : a ≤ b) (hr : 0 ≤ r) (h1 : a - r ≤ t)
    (h2 : t ≤ b + r) : ∃ u, |u| ≤ r ∧ a ≤ t - u ∧ t - u ≤ b := by
  rcases le_total (t - a) r with h | h
  · exact ⟨t - a, abs_le.mpr ⟨by linarith, h⟩, by linarith, by linarith⟩
  · exact ⟨r, (abs_of_nonneg hr).le, by linarith, by linarith⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.representsaInterval_sound {Z : Zonotope (Vec 𝕋 n)}
    (h : Z.representsaInterval = true) : -- --- CONCL ---
    ∃ lo hi : Vec ℝ n, Z.toSet = {x | ∀ i, lo i ≤ x i ∧ x i ≤ hi i} := by -- --- PROOF ---
  simp only [Zonotope.representsaInterval, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq] at h
  -- the checked condition, read as reals
  have hax : ∀ k i j, i ≠ j → toReal (Z.G k i) ≠ 0 → toReal (Z.G k j) = 0 := by
    intro k i j hij h0
    simp only [← ToRat.toReal_toRat] at h0 ⊢
    rcases h k i j with h | h | h
    · exact absurd h hij
    · exact absurd (by exact_mod_cast h) h0
    · exact_mod_cast h
  -- an empty error box: no points, and crossed bounds
  by_cases hE : ∀ i, toReal (Z.I_error.inf i) ≤ toReal (Z.I_error.sup i)
  swap
  · push Not at hE
    obtain ⟨i, hi⟩ := hE
    refine ⟨fun _ => 1, fun _ => 0, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨-, -, e, he, -⟩ := Set.mem_add.mp hx
      exact absurd ((he i).1.trans (he i).2) (not_le.mpr hi)
    · exact absurd ((hx i).1.trans (hx i).2) (by norm_num)
  refine ⟨fun i => toReal (Z.c i) + toReal (Z.I_error.inf i) - ∑ k, |toReal (Z.G k i)|,
    fun i => toReal (Z.c i) + toReal (Z.I_error.sup i) + ∑ k, |toReal (Z.G k i)|,
    Set.ext fun x => ⟨fun hx i => ?_, fun hx => ?_⟩⟩
  -- a point of the set is between the bounds
  · obtain ⟨p, hp, e, he, rfl⟩ := Set.mem_add.mp hx
    obtain ⟨α, hα, hp'⟩ := Zonotope.mem_nominalSet_iff.mp hp
    have hs : |∑ k, toReal (Z.G k i) * α k| ≤ ∑ k, |toReal (Z.G k i)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hα k))
    have h1 := abs_le.mp hs
    have h2 : toReal (Z.I_error.inf i) ≤ e i ∧ e i ≤ toReal (Z.I_error.sup i) := he i
    simp only [Pi.add_apply, hp' i]
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  -- a point between them, split row by row
  · have hu : ∀ i, ∃ u, |u| ≤ ∑ k, |toReal (Z.G k i)| ∧
        toReal (Z.I_error.inf i) ≤ x i - toReal (Z.c i) - u ∧
        x i - toReal (Z.c i) - u ≤ toReal (Z.I_error.sup i) := fun i =>
      aux_split (hE i) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (by linarith [(hx i).1]) (by linarith [(hx i).2])
    choose u hu1 hu2 using hu
    refine Set.mem_add.mpr ⟨fun i => toReal (Z.c i) + u i, Zonotope.mem_nominalSet_of_axes hax
      fun i => by simpa using hu1 i, fun i => x i - toReal (Z.c i) - u i, hu2, ?_⟩
    ext i
    simp

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
