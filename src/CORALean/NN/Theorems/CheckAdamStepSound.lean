module

public import CORALean.NN.Operations.CheckAdamStep
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

/-!
# Parameters that pass the check are a step of Adam

## Inputs
* `tol` – tolerance per entry
* `lr` – learning rate
* `b1` – decay of the first moment
* `b2` – decay of the second moment
* `ε` – constant added to the root
* `lam` – weight decay
* `t` – number of the step, from 1
* `ams` – whether the largest second moment is kept
* `w` – parameters
* `g` – gradients
* `m` – first moment before the step
* `v` – second moment before the step
* `vmax` – largest second moment before the step
* `w'` – claimed parameters
* `m'` – claimed first moment
* `v'` – claimed second moment
* `vmax'` – claimed largest second moment
* `lo` – lower bounds of the root
* `hi` – upper bounds of the root
* `i` – an entry

## Hypotheses
* `h` – the check passes

## Conclusion
* the claimed parameters lie within `tol` of the step with the exact square root
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NeuralNetwork.checkAdamStep_sound {tol lr b1 b2 ε lam : ℚ} {t : ℕ} {ams : Bool}
    {w g m v vmax w' m' v' vmax' lo hi : Fin n → ℚ}
    (h : NeuralNetwork.checkAdamStep tol lr b1 b2 ε lam t ams w g m v vmax w' m' v' vmax'
      lo hi = true) (i : Fin n) : -- --- CONCL ---
    let d : ℝ := g i + lam * w i
    let mn : ℝ := b1 * m i + (1 - b1) * d
    let vn : ℝ := b2 * v i + (1 - b2) * d ^ 2
    let top : ℝ := if ams then max (vmax i : ℝ) vn else vn
    |(m' i : ℝ) - mn| ≤ tol ∧ |(v' i : ℝ) - vn| ≤ tol ∧
      |(w' i : ℝ) - (w i - lr * (mn / (1 - (b1 : ℝ) ^ t)) /
        (Real.sqrt (top / (1 - (b2 : ℝ) ^ t)) + ε))| ≤ tol := by -- --- PROOF ---
  simp only [NeuralNetwork.checkAdamStep, decide_eq_true_eq] at h
  obtain ⟨hε, h⟩ := h
  obtain ⟨hm, hv, _, hlo, hlov, hvhi, hhi, h1, h2⟩ := h i
  intro d mn vn top
  set dq := g i + lam * w i with hdq
  set mnq := b1 * m i + (1 - b1) * dq with hmnq
  set vnq := b2 * v i + (1 - b2) * dq ^ 2 with hvnq
  set topq := if ams then max (vmax i) vnq else vnq with htopq
  -- the rational values are the real ones
  have emn : (mnq : ℝ) = mn := by simp [mnq, dq, mn, d]
  have evn : (vnq : ℝ) = vn := by simp [vnq, dq, vn, d]
  have etop : (topq : ℝ) = top := by
    simp only [topq, top, ← evn]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rw [← emn]
    exact_mod_cast hm
  · rw [← evn]
    exact_mod_cast hv
  rw [← emn, ← etop]
  -- the exact root lies between the two bounds
  set s := Real.sqrt ((topq : ℝ) / (1 - (b2 : ℝ) ^ t)) with hs
  have hl : (lo i : ℝ) ≤ s := by
    refine Real.le_sqrt_of_sq_le ?_
    exact_mod_cast hlov
  have hu : s ≤ (hi i : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hhi, ?_⟩
    exact_mod_cast hvhi
  have hlo' : (0 : ℝ) ≤ lo i := by exact_mod_cast hlo
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have a1 : |(w' i : ℝ) - (w i - lr * ((mnq : ℝ) / (1 - (b1 : ℝ) ^ t)) / (lo i + ε))| ≤ tol := by
    exact_mod_cast h1
  have a2 : |(w' i : ℝ) - (w i - lr * ((mnq : ℝ) / (1 - (b1 : ℝ) ^ t)) / (hi i + ε))| ≤ tol := by
    exact_mod_cast h2
  -- the step is monotone in the root, so the exact one lies between the two checked ones
  set c := (lr : ℝ) * ((mnq : ℝ) / (1 - (b1 : ℝ) ^ t)) with hc
  have p1 : (0 : ℝ) < lo i + ε := by linarith
  have p2 : (0 : ℝ) < s + ε := by linarith
  rw [abs_le] at a1 a2 ⊢
  rcases le_total 0 c with c0 | c0
  · have u : c / (s + ε) ≤ c / (lo i + ε) := div_le_div_of_nonneg_left c0 p1 (by linarith)
    have l : c / (hi i + ε) ≤ c / (s + ε) := div_le_div_of_nonneg_left c0 p2 (by linarith)
    exact ⟨by linarith [a2.1], by linarith [a1.2]⟩
  · have u : c / (lo i + ε) ≤ c / (s + ε) := by
      rw [div_le_div_iff₀ p1 p2]
      exact mul_le_mul_of_nonpos_left (by linarith) c0
    have l : c / (s + ε) ≤ c / (hi i + ε) := by
      rw [div_le_div_iff₀ p2 (by linarith)]
      exact mul_le_mul_of_nonpos_left (by linarith) c0
    exact ⟨by linarith [a1.1], by linarith [a2.2]⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
