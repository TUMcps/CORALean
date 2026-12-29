module

public import CORALean.Global.LinProg.Certify.Operations.NegativeDirection
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact test of positive semi-definiteness is right

## Inputs
* `n` – the dimension
* `M` – a rational matrix
* `x` – a real vector

## Hypotheses
* `symm` – it is symmetric
* `h` – no direction is found

## Conclusion
* the real quadratic form of the matrix is nonnegative
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Storing the entries keeps them. -/
private theorem negativeDirection.aux_stored {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    negativeDirection.step_read (Array.ofFn fun i => Array.ofFn fun j => M i j) = M := by
  funext i j
  simp [negativeDirection.step_read]

/-- The form of a matrix split at its first index. -/
private theorem negativeDirection.aux_split {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (symm : ∀ i j, M i j = M j i) (x : Fin (n + 1) → ℝ) : -- --- CONCL ---
    ∑ i, ∑ j, x i * (M i j : ℝ) * x j = (M 0 0 : ℝ) * x 0 ^ 2 +
      2 * x 0 * ∑ j : Fin n, (M 0 j.succ : ℝ) * x j.succ +
      ∑ i : Fin n, ∑ j : Fin n, x i.succ * (M i.succ j.succ : ℝ) * x j.succ := by -- --- PROOF ---
  simp only [Fin.sum_univ_succ, Finset.sum_add_distrib]
  have h : ∑ i : Fin n, x i.succ * (M i.succ 0 : ℝ) * x 0 =
      x 0 * ∑ j : Fin n, (M 0 j.succ : ℝ) * x j.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [symm i.succ 0]; ring
  have h' : ∑ j : Fin n, x 0 * (M 0 j.succ : ℝ) * x j.succ =
      x 0 * ∑ j : Fin n, (M 0 j.succ : ℝ) * x j.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, h']
  ring


-- =======================================  MAIN THEOREM  ======================================= --

theorem negativeDirection_eq_none {n : ℕ} {M : Matrix (Fin n) (Fin n) ℚ}
    (symm : ∀ i j, M i j = M j i) (h : negativeDirection M = none)
    (x : Fin n → ℝ) : -- --- CONCL ---
    0 ≤ ∑ i, ∑ j, x i * (M i j : ℝ) * x j := by -- --- PROOF ---
  induction n with
  | zero => simp
  | succ n ih =>
    rw [negativeDirection.aux_split M symm]
    unfold negativeDirection at h
    simp only at h
    split_ifs at h with hneg hzero
    -- a pivot zero: its row is zero and the rest decides
    · split at h
      · simp at h
      · rename_i hrow
        have hr : ∀ j : Fin n, M 0 j.succ = 0 := fun j => by
          have := List.find?_eq_none.mp hrow j (List.mem_finRange j)
          simpa using this
        have := ih (fun i j => symm _ _) (Option.map_eq_none_iff.mp h) fun j => x j.succ
        simpa [hzero, hr] using this
    -- a positive pivot: a square and the form of the complement
    · have ha : (0 : ℝ) < M 0 0 := by
        exact_mod_cast lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hzero)
      rw [negativeDirection.aux_stored fun i j =>
        M i.succ j.succ - M 0 i.succ * M 0 j.succ / M 0 0] at h
      have := ih (M := fun i j => M i.succ j.succ - M 0 i.succ * M 0 j.succ / M 0 0)
        (fun i j => by simp only [symm i.succ j.succ]; ring) (Option.map_eq_none_iff.mp h)
        fun j => x j.succ
      set r := ∑ j : Fin n, (M 0 j.succ : ℝ) * x j.succ with hrdef
      have hcross : ∑ i : Fin n, ∑ j : Fin n, x i.succ *
          ((M i.succ j.succ - M 0 i.succ * M 0 j.succ / M 0 0 : ℚ) : ℝ) * x j.succ =
          ∑ i : Fin n, ∑ j : Fin n, x i.succ * (M i.succ j.succ : ℝ) * x j.succ -
            r ^ 2 / M 0 0 := by
        rw [sq, hrdef, Finset.sum_mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
      rw [hcross] at this
      -- the square of `x₀ + r / a`
      have hsq : (M 0 0 : ℝ) * x 0 ^ 2 + 2 * x 0 * r =
          M 0 0 * (x 0 + r / M 0 0) ^ 2 - r ^ 2 / M 0 0 := by
        field_simp
        ring
      rw [hsq]
      have : 0 ≤ (M 0 0 : ℝ) * (x 0 + r / M 0 0) ^ 2 := by positivity
      linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
