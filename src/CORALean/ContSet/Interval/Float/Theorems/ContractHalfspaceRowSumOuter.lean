module

public import CORALean.ContSet.Interval.Float.Operations.ContractHalfspaceRowSum

@[expose] public section

/-!
# `Interval.contractHalfspaceRowSum` keeps every point of the box in the halfspace

With `t_k` the least value of the term `a_k x_k` over the box, `∑_k t_k - t_j ≤ ∑_{k ≠ j} a_k x_k`
at every point of it. So `a_j x_j ≤ c_j`, and the quotient rounds outward.

## Inputs
* `I` – interval box
* `a` – normal vector of the halfspace
* `b` – offset of the halfspace
* `x` – point of the box

## Hypotheses
* `hx` – `x` lies in the box
* `hab` – `x` satisfies the halfspace inequality

## Conclusion
* the point lies in the contracted box
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.contractHalfspaceRowSum_outer (I : Interval (Vec 𝕋 n)) (a : Vec 𝕋 n) (b : 𝕋)
    {x : Vec ℝ n} (hx : x ∈ I.toSet)
    (hab : ∑ j, toReal (a j) * x j ≤ toReal b) : -- --- CONCL ---
    x ∈ (I.contractHalfspaceRowSum a b).toSet := by -- --- PROOF ---
  have hlo : ∀ k, toReal (I.inf k) ≤ x k := fun k => (hx k).1
  have hhi : ∀ k, x k ≤ toReal (I.sup k) := fun k => (hx k).2
  -- the least value of each term over the box
  set t : Fin n → ℝ := fun k =>
    min (toReal (a k) * toReal (I.inf k)) (toReal (a k) * toReal (I.sup k)) with ht
  have hterm : ∀ k, t k ≤ toReal (a k) * x k := fun k => by
    rcases le_total 0 (toReal (a k)) with h | h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hlo k) h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hhi k) h)
  -- the row's own term, bounded by the rest of it over the box
  set total := sumDown fun k => minimum (mulDown (a k) (I.inf k)) (mulDown (a k) (I.sup k))
  set own : Fin n → 𝕋 := fun j => minimum (mulUp (a j) (I.inf j)) (mulUp (a j) (I.sup j))
  have hrow : ∀ j, toReal (a j) * x j ≤ toReal (subUp b (subDown total (own j))) := by
    intro j
    have h1 : toReal total ≤ ∑ k, t k :=
      (sumDown_le_sum _).trans (Finset.sum_le_sum fun k _ => by
        rw [toReal_minimum]
        exact min_le_min (mulDown_le_mul _ _) (mulDown_le_mul _ _))
    have h2 : ∑ k, t k - t j ≤ ∑ k, toReal (a k) * x k - toReal (a j) * x j := by
      rw [← Finset.sum_erase_eq_sub (Finset.mem_univ j),
        ← Finset.sum_erase_eq_sub (Finset.mem_univ j)]
      exact Finset.sum_le_sum fun k _ => hterm k
    have h3 : t j ≤ toReal (own j) := by
      rw [toReal_minimum]
      exact min_le_min (mul_le_mulUp _ _) (mul_le_mulUp _ _)
    -- the two differences, each rounded outward
    have h4 := subDown_le_sub total (own j)
    have h5 := sub_le_subUp b (subDown total (own j))
    linarith
  intro j
  have hr := hrow j
  set c := subUp b (subDown total (own j))
  constructor
  · -- the lower end moves only for a coefficient certified negative, and not past the upper end
    show toReal (if ltStrict (a j) zero then minimum (maximum (neg (divUp c (neg (a j))))
      (I.inf j)) (I.sup j) else I.inf j) ≤ x j
    split_ifs with hneg
    · have hn : 0 < toReal (neg (a j)) := by
        have := toReal_lt_of_ltStrict hneg
        rw [toReal_zero] at this
        rw [toReal_neg]
        linarith
      rw [toReal_minimum, toReal_maximum]
      refine (min_le_left _ _).trans (max_le ?_ (hlo j))
      have hd := div_le_divUp c (neg (a j)) hn
      have hq : -x j ≤ toReal c / toReal (neg (a j)) := by
        rw [le_div_iff₀ hn, toReal_neg]
        linarith
      rw [toReal_neg]
      linarith
    · exact hlo j
  · -- the upper end moves only for a coefficient certified positive
    show x j ≤ toReal (if ltStrict zero (a j) then minimum (maximum (divUp c (a j)) (I.inf j))
      (I.sup j) else I.sup j)
    split_ifs with hpos
    · have hp : 0 < toReal (a j) := by
        have := toReal_lt_of_ltStrict hpos
        rwa [toReal_zero] at this
      rw [toReal_minimum, toReal_maximum]
      refine le_min (le_max_of_le_left (le_trans ?_ (div_le_divUp _ _ hp))) (hhi j)
      rw [le_div_iff₀ hp, mul_comm]
      exact hr
    · exact hhi j

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
