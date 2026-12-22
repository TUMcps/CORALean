module

public import CORALean.NN.Operations.Basic
public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.ContSet.Interval.Float.Theorems.Basic

@[expose] public section

/-!
# The bound of a row on an error box holds

## Inputs
* `I` – the error box
* `a` – the row
* `e` – a point of the box

## Hypotheses
* `he` – `e` lies in the box

## Conclusion
* `|a e|` is at most the bound
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.errorBound_le (I : Interval (Vec 𝕋 k)) (a : Vec 𝕋 k) {e : Vec ℝ k}
    (he : e ∈ I.toSet) : -- --- CONCL ---
    |∑ j, toReal (a j) * e j| ≤ toReal (SetBasedNet.errorBound I a) := by -- --- PROOF ---
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_le_sumUp _))
  refine Finset.sum_le_sum fun j _ => ?_
  have hρ : |e j| ≤ toReal (maximum (I.sup j) (neg (I.inf j))) := by
    have h1 : toReal (I.inf j) ≤ e j := (he j).1
    have h2 : e j ≤ toReal (I.sup j) := (he j).2
    rw [toReal_maximum, toReal_neg, abs_le]
    constructor
    · linarith [le_max_right (toReal (I.sup j)) (-toReal (I.inf j))]
    · linarith [le_max_left (toReal (I.sup j)) (-toReal (I.inf j))]
  rw [abs_mul]
  refine le_trans ?_ (mul_le_mulUp _ _)
  rw [toReal_absolute]
  exact mul_le_mul_of_nonneg_left hρ (abs_nonneg _)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
