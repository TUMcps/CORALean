module

public import CORALean.DiscrDynamics.MarkovChain.Operations.ConvertFloat
public import CORALean.DiscrDynamics.MarkovChain.Operations.ConvertTransitionMatrix
public import CORALean.Global.Float.Instances.Real.Instances

@[expose] public section

/-!
# The generic `convertTransitionMatrix` is the exact one

At `ℝ` and `gamma > 0`, `MarkovChain.convertFloat` returns `MarkovChain.convertT` of both matrices,
`MarkovChain.gammaFull` and `MarkovChain.projMat`.

## Inputs
* `T` – matrices of the inputs
* `OT` – those over a step
* `γ` – gamma

## Hypotheses
* `gamma_pos` – positive, as CORA.cpp requires

## Conclusion
* the four matrices are the exact ones
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {N m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A fold of additions from the right is the sum. -/
private theorem MarkovChain.aux_foldSum (f : Fin m → ℝ) : -- --- CONCL ---
    (List.finRange m).foldr (fun k acc => addUp (f k) acc) zero = ∑ k, f k := by -- --- PROOF ---
  have gen : ∀ l : List (Fin m), l.foldr (fun k acc => addUp (f k) acc) zero = (l.map f).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldr_cons, ih, List.map_cons, List.sum_cons]
      rfl
  rw [gen, Fin.sum_univ_def]

/-- The weights are CORA's, the columns normalized. -/
private theorem MarkovChain.aux_gamma {γ : ℝ} (gamma_pos : 0 < γ) (i j : Fin m) : -- --- CONCL ---
    MarkovChain.step_gammaFloat m γ i j = MarkovChain.gamma m γ i j := by -- --- PROOF ---
  -- the square of the index difference, added up exactly
  have sq : ∀ a b : Fin m, (List.range (((a : ℤ) - (b : ℤ)).natAbs ^ 2)).foldl
      (fun a (_ : ℕ) => addUp a one) (zero : ℝ) = (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) ^ 2 := by
    intro a b
    have count : ∀ k : ℕ, (List.range k).foldl (fun a (_ : ℕ) => addUp a one) (zero : ℝ) = k := by
      intro k
      induction k with
      | zero => exact Nat.cast_zero.symm
      | succ k ih =>
        rw [List.range_succ, List.foldl_concat, ih, Nat.cast_succ]
        rfl
    rw [count, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
    push_cast
    rfl
  -- a positive sum of positive weights, so CORA's guard does not apply
  have pos : (0 : ℝ) < ∑ k : Fin m,
      1 / ((((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2 + γ) :=
    Finset.sum_pos (fun k _ => by positivity) ⟨j, Finset.mem_univ j⟩
  unfold MarkovChain.step_gammaFloat MarkovChain.gamma
  simp only [sq, MarkovChain.aux_foldSum]
  rw [if_pos pos.ne']
  rfl


-- =======================================  MAIN THEOREM  ======================================= --

theorem MarkovChain.convertFloat_eq (T OT : Fin m → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) {γ : ℝ}
    (gamma_pos : 0 < γ) : -- --- CONCL ---
    let out := MarkovChain.convertFloat T OT γ
    out.1 = MarkovChain.convertT T ∧ out.2.1 = MarkovChain.convertT OT ∧
      out.2.2.1 = MarkovChain.gammaFull N m γ ∧
        out.2.2.2 = MarkovChain.projMat N m := by -- --- PROOF ---
  -- only the weights need an argument
  refine ⟨rfl, rfl, ?_, rfl⟩
  funext a b
  simp only [MarkovChain.convertFloat, MarkovChain.gammaFull, MarkovChain.aux_gamma gamma_pos]
  rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
