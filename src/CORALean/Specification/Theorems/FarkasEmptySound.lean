module

public import CORALean.Specification.Operations.FarkasEmpty
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A certified system has no point

If `farkasEmpty` accepts, no real point satisfies every row.

## Inputs
* `rows` – the rows `(a, b)`
* `y` – the weights
* `x` – a point

## Hypotheses
* `h` – the weights are accepted
* `hx` – `x` satisfies every row

## Conclusion
* no such point exists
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

/-- The combined rows hold at a point of all rows, for nonnegative weights. -/
private theorem aux_combine (x : Fin n → ℝ) (l : List (ℚ × (Fin n → 𝕋) × 𝕋))
    (hy : ∀ p ∈ l, 0 ≤ p.1)
    (hx : ∀ p ∈ l, ∑ i, toReal (p.2.1 i) * x i ≤ toReal p.2.2) : -- --- CONCL ---
    ∑ i, ((l.map fun p => p.1 * ToRat.toRat (p.2.1 i)).sum : ℝ) * x i ≤
      ((l.map fun p => p.1 * ToRat.toRat p.2.2).sum : ℝ) := by -- --- PROOF ---
  induction l with
  | nil => simp
  | cons p l ih =>
    have h0 : (0 : ℝ) ≤ (p.1 : ℝ) := Rat.cast_nonneg.2 (hy p (by simp))
    have hp := mul_le_mul_of_nonneg_left (hx p (by simp)) h0
    have hr := ih (fun q hq => hy q (by simp [hq])) (fun q hq => hx q (by simp [hq]))
    have e : ∀ i, (((p :: l).map fun p => p.1 * ToRat.toRat (p.2.1 i)).sum : ℝ) * x i =
        (p.1 : ℝ) * (toReal (p.2.1 i) * x i) +
          ((l.map fun p => p.1 * ToRat.toRat (p.2.1 i)).sum : ℝ) * x i := fun i => by
      rw [List.map_cons, List.sum_cons]
      push_cast [ToRat.toReal_toRat]
      ring
    have e' : (((p :: l).map fun p => p.1 * ToRat.toRat p.2.2).sum : ℝ) =
        (p.1 : ℝ) * toReal p.2.2 + ((l.map fun p => p.1 * ToRat.toRat p.2.2).sum : ℝ) := by
      rw [List.map_cons, List.sum_cons]
      push_cast [ToRat.toReal_toRat]
      ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, ← Finset.mul_sum, e']
    exact add_le_add hp hr


-- =======================================  MAIN THEOREM  ======================================= --

/-- Accepted weights: no point satisfies every row. -/
theorem farkasEmpty_sound (rows : List ((Fin n → 𝕋) × 𝕋)) (y : List ℚ)
    (h : farkasEmpty rows y = true) (x : Fin n → ℝ)
    (hx : ∀ r ∈ rows, ∑ i, toReal (r.1 i) * x i ≤ toReal r.2) : -- --- CONCL ---
    False := by -- --- PROOF ---
  simp only [farkasEmpty, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨-, hy⟩, h0⟩, hneg⟩ := h
  have hc := aux_combine x (y.zip rows) (fun p hp => hy _ (List.of_mem_zip hp).1)
    (fun p hp => hx _ (List.of_mem_zip hp).2)
  have h0 : ∀ i : Fin n,
      ((y.zip rows).map fun p => p.1 * ToRat.toRat (p.2.1 i)).sum = 0 :=
    fun i => h0 i (List.mem_finRange i)
  simp only [h0, Rat.cast_zero, zero_mul, Finset.sum_const_zero] at hc
  have : (((y.zip rows).map fun p => p.1 * ToRat.toRat p.2.2).sum : ℝ) < 0 :=
    Rat.cast_lt_zero.2 hneg
  linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
