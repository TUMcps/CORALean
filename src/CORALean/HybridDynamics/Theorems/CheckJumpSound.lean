module

public import CORALean.HybridDynamics.Operations.CheckJump
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-!
# An accepted jump is on the guard and applies the reset, up to the tolerance

## Inputs
* `tol` – tolerance
* `C` – inequality rows of the guard
* `d` – their offsets
* `Ce` – equality rows of the guard
* `de` – their offsets
* `A` – matrix of the reset
* `c` – offset of the reset
* `x` – state before the jump
* `x'` – state after it

## Hypotheses
* `h` – the check accepts

## Conclusion
* over ℝ, `x` satisfies every row of the guard and `x'` is the image of `x`, up to `tol`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {n m k l : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem HybridAutomaton.checkJump_sound {tol : ℚ} {C : Fin m → Fin n → ℚ} {d : Fin m → ℚ}
    {Ce : Fin k → Fin n → ℚ} {de : Fin k → ℚ} {A : Fin l → Fin n → ℚ} {c : Fin l → ℚ}
    {x : Fin n → ℚ} {x' : Fin l → ℚ}
    (h : HybridAutomaton.checkJump tol C d Ce de A c x x' = true) : -- --- CONCL ---
    (∀ i, (∑ j, (C i j : ℝ) * x j) ≤ d i + tol) ∧
      (∀ i, |(∑ j, (Ce i j : ℝ) * x j) - de i| ≤ tol) ∧
      (∀ i, |(x' i : ℝ) - ((∑ j, (A i j : ℝ) * x j) + c i)| ≤ tol) := by -- --- PROOF ---
  obtain ⟨hC, hE, hA⟩ := of_decide_eq_true h
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have := (Rat.cast_le (K := ℝ)).mpr (hC i)
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_abs] using this
  · have := (Rat.cast_le (K := ℝ)).mpr (hE i)
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_abs] using this
  · have := (Rat.cast_le (K := ℝ)).mpr (hA i)
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_abs] using this

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
