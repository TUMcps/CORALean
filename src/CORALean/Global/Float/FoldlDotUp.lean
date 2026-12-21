module

public import CORALean.Global.Float.SoundFloatArithmetic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# A dot product summed from the left, every step rounded up, bounds the real one

`Σ_j a_j x_j` as CORA.cpp's confirm check sums a row, `s ← s + a_j x_j` over `j = 0, …, k - 1`
from `0`, each product and each sum rounded up: every rounding only raises the value, so the real
sum is at most the float one.

## Inputs
* `k` – length
* `a` – coefficients
* `x` – point

## Hypotheses
* none

## Conclusion
* the real dot product is at most the float sum
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- From any start `s` and over any list of indices. -/
private theorem aux_foldl {ι : Type} (a x : ι → 𝕋) (l : List ι) (s : 𝕋) : -- --- CONCL ---
    toReal s + (l.map fun j => toReal (a j) * toReal (x j)).sum ≤
      toReal (l.foldl (fun s j => addUp s (mulUp (a j) (x j))) s) := by -- --- PROOF ---
  induction l generalizing s with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    refine le_trans ?_ (ih _)
    have h1 := mul_le_mulUp (a j) (x j)
    have h2 := add_le_addUp s (mulUp (a j) (x j))
    linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem sum_mul_le_foldl_addUp_mulUp {k : ℕ} (a x : Fin k → 𝕋) :
    ∑ j, toReal (a j) * toReal (x j) ≤
      toReal ((List.finRange k).foldl (fun s j => addUp s (mulUp (a j) (x j))) zero) := by
  have h := aux_foldl a x (List.finRange k) zero
  rw [toReal_zero, zero_add] at h
  rwa [Fin.sum_univ_def]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
