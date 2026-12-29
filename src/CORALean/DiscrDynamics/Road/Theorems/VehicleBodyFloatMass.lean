module

public import CORALean.DiscrDynamics.Road.Operations.VehicleBodyFloat
public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Widening by the vehicle body keeps the probability

At `ℝ`, if the new cells cover every widened old cell that has a probability,
`Road.vehicleBodyFloat` keeps the total probability, and no cell gets a negative one from
probabilities that are none.

## Inputs
* `K` – number of old cells
* `N` – number of new cells
* `old` – dividers of the old cells
* `new` – dividers of the new cells
* `stretch` – length of the body
* `p` – probability of every old cell

## Hypotheses
* `stretch_nonneg` – the length of the body is not negative
* `old_lt` – the old cells have positive width
* `new_le` – the new dividers do not decrease
* `cover` – the new cells cover the widened old cells that have a probability
* `p_nonneg` – no probability is negative

## Conclusion
* the probabilities are not negative, have the total of the old ones, and a cell apart from every
  widened old cell has none
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The length that `[lo, hi]` shares with `[l, u]` is the growth of the point clamped to it. -/
private theorem Road.aux_part {lo hi l u : ℝ} (h : lo ≤ hi) (hlu : l ≤ u) : -- --- CONCL ---
    (if min hi u + -max lo l ≤ 0 then 0 else min hi u + -max lo l) =
      max lo (min hi u) - max lo (min hi l) := by -- --- PROOF ---
  split_ifs with hp <;>
    rcases le_total hi u with h1 | h1 <;> rcases le_total hi l with h2 | h2 <;>
    rcases le_total lo l with h3 | h3 <;> rcases le_total lo u with h4 | h4 <;>
    simp [h, h1, h2, h3, h4] at hp ⊢ <;>
    linarith

/-- A fold of additions is the sum. -/
private theorem Road.aux_fold {ι : Type} (f : ι → ℝ) (g : ℝ → ι → ℝ) (hg : ∀ q i, g q i = q + f i) :
    ∀ (l : List ι) (s : ℝ), l.foldl g s = s + (l.map f).sum := by
  intro l
  induction l with
  | nil => intro s; simp
  | cons i l ih => intro s; simp [ih, hg, add_assoc]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Road.vehicleBodyFloat_mass {K N : ℕ} (old : Fin (K + 1) → ℝ) (new : Fin (N + 1) → ℝ)
    (stretch : ℝ) (p : Fin K → ℝ) (stretch_nonneg : 0 ≤ stretch)
    (old_lt : ∀ i : Fin K, old i.castSucc < old i.succ)
    (new_le : ∀ j : Fin N, new j.castSucc ≤ new j.succ)
    (cover : ∀ i : Fin K, p i ≠ 0 → new 0 ≤ old i.castSucc - stretch / 2 ∧
      old i.succ + stretch / 2 ≤ new (Fin.last N))
    (p_nonneg : ∀ i, 0 ≤ p i) : -- --- CONCL ---
    (∀ j, 0 ≤ Road.vehicleBodyFloat old new stretch p j) ∧
      ∑ j, Road.vehicleBodyFloat old new stretch p j = ∑ i, p i ∧
      ∀ j : Fin N, (∀ i, p i ≠ 0 → new j.succ ≤ old i.castSucc - stretch / 2 ∨
          old i.succ + stretch / 2 ≤ new j.castSucc) →
        Road.vehicleBodyFloat old new stretch p j = 0 := by -- --- PROOF ---
  set low := fun i : Fin K => old i.castSucc - stretch / 2 with hlow
  set high := fun i : Fin K => old i.succ + stretch / 2 with hhigh
  have wide : ∀ i, low i < high i := fun i => by
    have := old_lt i
    simp only [hlow, hhigh]; linarith
  -- the point clamped to the widened cell
  set c := fun (i : Fin K) (x : ℝ) => max (low i) (min (high i) x) with hc
  have mono : ∀ i x y, x ≤ y → c i x ≤ c i y := fun i x y h =>
    max_le_max le_rfl (min_le_min le_rfl h)
  -- every cell is the sum of the shares
  have cell : ∀ j, Road.vehicleBodyFloat old new stretch p j =
      ∑ i, p i * ((c i (new j.succ) - c i (new j.castSucc)) / (high i - low i)) := by
    intro j
    unfold Road.vehicleBodyFloat
    rw [Road.aux_fold (fun i => p i * ((c i (new j.succ) - c i (new j.castSucc)) /
      (high i - low i))), Fin.sum_univ_def]
    exact zero_add _
    intro q i
    have h1 : old i.castSucc + -(1 / 2 * stretch) = low i := by simp only [hlow]; ring
    have h2 : old i.succ + 1 / 2 * stretch = high i := by simp only [hhigh]; ring
    have share : (if decide (min (old i.succ + 1 / 2 * stretch) (new j.succ) +
          -max (old i.castSucc + -(1 / 2 * stretch)) (new j.castSucc) ≤ 0) = true then (0 : ℝ)
        else (min (old i.succ + 1 / 2 * stretch) (new j.succ) +
          -max (old i.castSucc + -(1 / 2 * stretch)) (new j.castSucc)) /
          (old i.succ + 1 / 2 * stretch + -(old i.castSucc + -(1 / 2 * stretch)))) =
        (c i (new j.succ) - c i (new j.castSucc)) / (high i - low i) := by
      -- the run's share is the growth of the clamped point over the width
      rw [h1, h2, ← sub_eq_add_neg (high i)]
      have part := Road.aux_part (wide i).le (new_le j)
      simp only [hc, decide_eq_true_eq]
      rw [← part]
      split_ifs <;> simp
    -- an old cell without probability adds nothing, else its share
    by_cases h0 : p i = 0
    · rw [h0, zero_mul, add_zero]
      exact if_pos (by
        rw [Bool.and_eq_true]
        exact ⟨decide_eq_true (le_refl (0 : ℝ)), decide_eq_true (le_refl (0 : ℝ))⟩)
    · have hne : ¬ (decide (p i ≤ 0) && decide (0 ≤ p i)) = true := by
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact fun h => h0 (le_antisymm h.1 h.2)
      refine Eq.trans (if_neg hne) ?_
      exact congrArg (fun s => q + p i * s) share
  refine ⟨fun j => ?_, ?_, fun j apart => ?_⟩
  -- the shares are not negative
  · rw [cell]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (p_nonneg i) (div_nonneg ?_ ?_)
    · exact sub_nonneg.2 (mono i _ _ (new_le j))
    · exact sub_nonneg.2 (wide i).le
  -- the shares of one old cell telescope to one
  · simp only [cell]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : p i = 0
    · simp [h0]
    obtain ⟨lower, upper⟩ := cover i h0
    -- the growths add up to the width of the widened cell
    have tele : ∑ j : Fin N, (c i (new j.succ) - c i (new j.castSucc)) = high i - low i := by
      have key : ∀ (M : ℕ) (f : Fin (M + 1) → ℝ),
          ∑ j : Fin M, (f j.succ - f j.castSucc) = f (Fin.last M) - f 0 := by
        intro M f
        rw [Finset.sum_sub_distrib]
        have h1 := Fin.sum_univ_succ f
        have h2 := Fin.sum_univ_castSucc f
        linarith
      rw [key N (fun j => c i (new j))]
      have top : c i (new (Fin.last N)) = high i := by
        simp only [hc]
        rw [min_eq_left upper, max_eq_right (wide i).le]
      have bot : c i (new 0) = low i := by
        simp only [hc]
        rw [min_eq_right (le_trans lower (wide i).le), max_eq_left lower]
      rw [top, bot]
    rw [← Finset.mul_sum, ← Finset.sum_div, tele, div_self (sub_pos.2 (wide i)).ne', mul_one]
  -- a cell apart from a widened cell shares nothing with it
  · rw [cell]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h0 : p i = 0
    · rw [h0, zero_mul]
    have same : c i (new j.succ) = c i (new j.castSucc) := by
      rcases apart i h0 with h | h
      · have h' : new j.succ ≤ low i := h
        have h'' : new j.castSucc ≤ low i := le_trans (new_le j) h'
        simp only [hc]
        rw [max_eq_left (le_trans (min_le_right _ _) h'),
          max_eq_left (le_trans (min_le_right _ _) h'')]
      · have h' : high i ≤ new j.castSucc := h
        simp only [hc]
        rw [min_eq_left h', min_eq_left (le_trans h' (new_le j))]
    rw [same, sub_self, zero_div, mul_zero]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
