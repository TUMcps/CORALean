module

public import CORALean.ContSet.Interval.Float.Theorems.MulBetweenCorners
public import CORALean.ContSet.Zonotope.Float.Operations.TripleTerms
public import CORALean.Global.Float.ListSum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The terms of a contraction bracket it

The sum of the lower ends of `Zonotope.tripleTerms` is below the contraction of the tensor with the
three vectors, that of the upper ends above it.

## Inputs
* `T` – tensor
* `u` – first vector
* `v` – second vector
* `w` – third vector
* `i` – output coordinate

## Hypotheses
* none

## Conclusion
* contraction between the two sums
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.tripleTerms_bracket (T : Fin m → Fin n → Mat 𝕋 n n) (u v w : Vec 𝕋 n)
    (i : Fin m) : -- --- CONCL ---
    toReal (listSumDown ((Zonotope.tripleTerms T u v w i).map (·.inf)))
        ≤ ∑ a, ∑ b, ∑ c, toReal (T i a b c) * toReal (u a) * toReal (v b) * toReal (w c)
      ∧ ∑ a, ∑ b, ∑ c, toReal (T i a b c) * toReal (u a) * toReal (v b) * toReal (w c)
        ≤ toReal (listSumUp ((Zonotope.tripleTerms T u v w i).map (·.sup))) := by -- --- PROOF ---
  -- the bounds of one term
  have hq : ∀ j k, toReal (mulDown (u j) (v k)) ≤ toReal (u j) * toReal (v k) ∧
      toReal (u j) * toReal (v k) ≤ toReal (mulUp (u j) (v k)) := fun j k =>
    ⟨mulDown_le_mul _ _, mul_le_mulUp _ _⟩
  have hr := fun j k l => Interval.mul_between_corners (hq j k).1 (hq j k).2
    (le_refl (toReal (w l))) (le_refl (toReal (w l)))
  have ht := fun j k l => Interval.mul_between_corners (le_refl (toReal (T i j k l)))
    (le_refl (toReal (T i j k l))) (hr j k l).1 (hr j k l).2
  -- the triple sum as the sum of a list
  have e : ∀ a b c, toReal (T i a b c) * toReal (u a) * toReal (v b) * toReal (w c)
      = toReal (T i a b c) * (toReal (u a) * toReal (v b) * toReal (w c)) := fun a b c => by ring
  have s : ∀ f : Fin n → Fin n → Fin n → ℝ, ∑ a, ∑ b, ∑ c, f a b c
      = ((List.finRange n).flatMap fun j => (List.finRange n).flatMap fun k =>
          (List.finRange n).map fun l => f j k l).sum := fun f => by
    simp only [Fin.sum_univ_def, List.flatMap_def, List.sum_flatten, List.map_map,
        Function.comp_def]
  simp only [e]
  constructor
  · refine (listSumDown_le _).trans ?_
    simp only [Zonotope.tripleTerms, List.map_flatMap, List.map_map, Function.comp_def, ← s]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
      Finset.sum_le_sum fun l _ => (ht j k l).1
  · refine le_trans ?_ (sum_le_listSumUp _)
    simp only [Zonotope.tripleTerms, List.map_flatMap, List.map_map, Function.comp_def, ← s]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
      Finset.sum_le_sum fun l _ => (ht j k l).2

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
