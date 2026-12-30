module

public import CORALean.Specification.Operations.BallInRows
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# An accepted pair of radii bounds the distance to the boundary from both sides

Every point within `r` of `x` satisfies every row, and some point within `R` of `x` makes a row
tight.

## Inputs
* `rows` – the rows `(a, b)`
* `x` – the point
* `r` – the lower radius
* `R` – the upper radius

## Hypotheses
* `h` – the radii are accepted

## Conclusion
* the ball of radius `r` satisfies the rows, and a row is tight within `R`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The sum over the indices in order, read at the reals. -/
private theorem aux_sum (f : Fin n → ℚ) :
    ((((List.finRange n).map f).sum : ℚ) : ℝ) = ∑ i, (f i : ℝ) := by
  rw [← Fin.sum_univ_def]
  exact Rat.cast_sum _ _


-- =======================================  MAIN THEOREM  ======================================= --

/-- The ball of radius `r` satisfies every row, and a row is tight within the radius `R`. -/
theorem ballInRows_sound (rows : List ((Fin n → 𝕋) × 𝕋)) (x : Fin n → 𝕋) (r R : ℚ)
    (h : ballInRows rows x r R = true) : -- --- CONCL ---
    (∀ y : Fin n → ℝ, ∑ i, (y i - toReal (x i)) ^ 2 ≤ (r : ℝ) ^ 2 →
      ∀ p ∈ rows, ∑ i, toReal (p.1 i) * y i ≤ toReal p.2) ∧
    (∃ p ∈ rows, ∃ y : Fin n → ℝ, ∑ i, (y i - toReal (x i)) ^ 2 ≤ (R : ℝ) ^ 2 ∧
      ∑ i, toReal (p.1 i) * y i = toReal p.2) := by -- --- PROOF ---
  simp only [ballInRows, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true] at h
  obtain ⟨⟨⟨hr, -⟩, hall⟩, p, hp, hnorm, hR⟩ := h
  -- the slack and the squared norm of a row at the reals
  have hs : ∀ q : (Fin n → 𝕋) × 𝕋, ((ToRat.toRat q.2 - ((List.finRange n).map fun i =>
      ToRat.toRat (q.1 i) * ToRat.toRat (x i)).sum : ℚ) : ℝ) =
      toReal q.2 - ∑ i, toReal (q.1 i) * toReal (x i) := fun q => by
    rw [Rat.cast_sub, aux_sum]
    simp only [Rat.cast_mul, ToRat.toReal_toRat]
  have hN : ∀ q : (Fin n → 𝕋) × 𝕋, ((((List.finRange n).map fun i =>
      ToRat.toRat (q.1 i) ^ 2).sum : ℚ) : ℝ) = ∑ i, toReal (q.1 i) ^ 2 := fun q => by
    rw [aux_sum]
    simp only [Rat.cast_pow, ToRat.toReal_toRat]
  have split : ∀ (q : (Fin n → 𝕋) × 𝕋) (y : Fin n → ℝ), ∑ i, toReal (q.1 i) * y i =
      ∑ i, toReal (q.1 i) * toReal (x i) + ∑ i, toReal (q.1 i) * (y i - toReal (x i)) := by
    intro q y
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · -- Cauchy-Schwarz: the row moves by at most `r` times its norm, which is within its slack
    intro y hy q hq
    obtain ⟨h0, h2⟩ := hall q hq
    -- the two decided inequalities, read at the reals
    have h0' := (Rat.cast_le (K := ℝ)).2 h0
    have h2' := (Rat.cast_le (K := ℝ)).2 h2
    rw [Rat.cast_zero, hs] at h0'
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, hs, hN] at h2'
    -- Cauchy-Schwarz and the radius
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => toReal (q.1 i))
      (fun i => y i - toReal (x i))
    have hsq : (∑ i, toReal (q.1 i) * (y i - toReal (x i))) ^ 2 ≤
        (toReal q.2 - ∑ i, toReal (q.1 i) * toReal (x i)) ^ 2 :=
      cs.trans (le_trans (mul_le_mul_of_nonneg_left hy
        (Finset.sum_nonneg fun i _ => sq_nonneg _)) (by rw [mul_comm]; exact h2'))
    have := (le_abs_self _).trans (abs_le_of_sq_le_sq hsq h0')
    rw [split]
    linarith
  · -- the foot of the perpendicular on the row's hyperplane
    have hR' := (Rat.cast_le (K := ℝ)).2 hR
    have hn' := (Rat.cast_lt (K := ℝ)).2 hnorm
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, hs, hN] at hR'
    rw [Rat.cast_zero, hN] at hn'
    -- the foot `x + s / N a`, with the slack `s` and the squared norm `N` of the row
    set s := toReal p.2 - ∑ i, toReal (p.1 i) * toReal (x i) with hsdef
    set N := ∑ i, toReal (p.1 i) ^ 2 with hNdef
    refine ⟨p, hp, fun i => toReal (x i) + s / N * toReal (p.1 i), ?_, ?_⟩
    · have e : ∑ i, (toReal (x i) + s / N * toReal (p.1 i) - toReal (x i)) ^ 2 = s ^ 2 / N := by
        simp only [add_sub_cancel_left, mul_pow, ← Finset.mul_sum, ← hNdef]
        field_simp
      rw [e, div_le_iff₀ hn']
      exact hR'
    · have e : ∑ i, toReal (p.1 i) * (s / N * toReal (p.1 i)) = s := by
        have : ∀ i, toReal (p.1 i) * (s / N * toReal (p.1 i)) = s / N * toReal (p.1 i) ^ 2 :=
          fun i => by ring
        simp only [this, ← Finset.mul_sum, ← hNdef]
        field_simp
      rw [split]
      simp only [add_sub_cancel_left]
      rw [e, hsdef]
      ring

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
