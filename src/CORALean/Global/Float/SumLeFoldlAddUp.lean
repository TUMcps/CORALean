module

public import CORALean.Global.Float.SoundFloatArithmetic
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# A sum of products from the first term on, rounded up, is an upper bound

`foldl` over the indices with `addUp` and `mulUp`, the order of a loop in CORA.cpp.

## Inputs
* `g` – first factors
* `h` – second factors
* `v` – terms

## Hypotheses
* `hv` – each term below its product

## Conclusion
* the sum of the terms is below the folded one
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {d : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The bound over a list, from any start. -/
private theorem aux_foldl {ι : Type} (g h : ι → 𝕋) {v : ι → ℝ}
    (hv : ∀ k, v k ≤ toReal (g k) * toReal (h k)) : -- --- CONCL ---
    ∀ (l : List ι) (s : 𝕋), toReal s + (l.map v).sum
      ≤ toReal (l.foldl (fun s k => addUp s (mulUp (g k) (h k))) s) := by -- --- PROOF ---
  intro l
  induction l with
  | nil => intro s; simp
  | cons k l ih =>
    intro s
    refine le_trans ?_ (ih _)
    rw [List.map_cons, List.sum_cons]
    linarith [add_le_addUp s (mulUp (g k) (h k)), mul_le_mulUp (g k) (h k), hv k]


-- =======================================  MAIN THEOREM  ======================================= --

theorem sum_le_foldl_addUp (g h : Fin d → 𝕋) {v : Fin d → ℝ}
    (hv : ∀ k, v k ≤ toReal (g k) * toReal (h k)) :
    ∑ k, v k ≤ toReal ((List.finRange d).foldl
      (fun s k => addUp s (mulUp (g k) (h k))) zero) := by
  have hs := aux_foldl g h hv (List.finRange d) zero
  rwa [toReal_zero, zero_add, ← List.ofFn_eq_map, List.sum_ofFn] at hs

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
