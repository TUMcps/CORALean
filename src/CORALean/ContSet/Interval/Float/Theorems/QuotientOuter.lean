module

public import CORALean.ContSet.Interval.Float.Operations.Quotient
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# `Interval.quotient` holds every quotient

For a divisor `b` in `[c, d]`, `0 < c`, the number `1/b` lies between `1/d` and `1/c`, so `a/b` is
at least the smaller of `a/c` and `a/d`, and each of them is at least its division rounded down. A
divisor below `0` is the same with both operands negated.

## Inputs
* `I` – dividend
* `J` – divisor
* `x` – member of the dividend
* `y` – member of the divisor

## Hypotheses
* `hJ` – no entry of the divisor holds `0`
* `hx` – `x` lies in the dividend
* `hy` – `y` lies in the divisor

## Conclusion
* the entrywise quotient of two members lies in the box
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The quotient by a positive divisor, between the rounded quotients of the ends. -/
private theorem Interval.aux_quotient_pos {a₁ a₂ c d : 𝕋} {a b : ℝ} (hc : 0 < toReal c)
    (ha₁ : toReal a₁ ≤ a) (ha₂ : a ≤ toReal a₂) (hb₁ : toReal c ≤ b)
    (hb₂ : b ≤ toReal d) : -- --- CONCL ---
    toReal (minimum (divDown a₁ c) (divDown a₁ d)) ≤ a / b ∧
      a / b ≤ toReal (maximum (divUp a₂ c) (divUp a₂ d)) := by -- --- PROOF ---
  have hb : 0 < b := hc.trans_le hb₁
  have hd : 0 < toReal d := hb.trans_le hb₂
  rw [toReal_minimum, toReal_maximum]
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right ha₁ hb.le)
    rcases le_total 0 (toReal a₁) with h | h
    · exact (min_le_right _ _).trans ((divDown_le_div _ _ hd).trans
        (div_le_div_of_nonneg_left h hb hb₂))
    · refine (min_le_left _ _).trans ((divDown_le_div _ _ hc).trans ?_)
      rw [div_le_div_iff₀ hc hb]
      exact mul_le_mul_of_nonpos_left hb₁ h
  · refine le_trans (div_le_div_of_nonneg_right ha₂ hb.le) ?_
    rcases le_total 0 (toReal a₂) with h | h
    · exact (div_le_div_of_nonneg_left h hc hb₁).trans
        ((div_le_divUp _ _ hc).trans (le_max_left _ _))
    · refine le_trans ?_ ((div_le_divUp _ _ hd).trans (le_max_right _ _))
      rw [div_le_div_iff₀ hb hd]
      exact mul_le_mul_of_nonpos_left hb₂ h


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.quotient_outer (I J : Interval (Vec 𝕋 n))
    (hJ : ∀ i, ltStrict zero (J.inf i) = true ∨ ltStrict (J.sup i) zero = true) {x y : Vec ℝ n}
    (hx : x ∈ I.toSet) (hy : y ∈ J.toSet) : -- --- CONCL ---
    (fun i => x i / y i) ∈ (I.quotient J).toSet := by -- --- PROOF ---
  intro i
  have hx' : toReal (I.inf i) ≤ x i ∧ x i ≤ toReal (I.sup i) := hx i
  have hy' : toReal (J.inf i) ≤ y i ∧ y i ≤ toReal (J.sup i) := hy i
  show toReal ((I.quotient J).inf i) ≤ x i / y i ∧ x i / y i ≤ toReal ((I.quotient J).sup i)
  unfold Interval.quotient
  by_cases hp : ltStrict zero (J.inf i) = true
  · -- a divisor above `0`
    have hc : 0 < toReal (J.inf i) := by simpa [toReal_zero] using toReal_lt_of_ltStrict hp
    simp only [hp, if_true]
    exact Interval.aux_quotient_pos hc hx'.1 hx'.2 hy'.1 hy'.2
  · -- a divisor below `0`: both operands negated
    have hd : toReal (J.sup i) < 0 := by
      simpa [toReal_zero] using toReal_lt_of_ltStrict ((hJ i).resolve_left hp)
    simp only [hp, if_false, Bool.false_eq_true]
    rw [← neg_div_neg_eq (x i) (y i)]
    refine Interval.aux_quotient_pos ?_ ?_ ?_ ?_ ?_ <;> rw [toReal_neg] <;>
      linarith [hx'.1, hx'.2, hy'.1, hy'.2]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
