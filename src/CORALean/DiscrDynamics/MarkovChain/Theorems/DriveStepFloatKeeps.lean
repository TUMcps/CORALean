module

public import CORALean.DiscrDynamics.MarkovChain.Operations.DriveStepFloat
public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# A step of a driven chain keeps the probability of every state

At `ℝ`, `MarkovChain.driveStepFloat` is a step of the Markov chain of every input followed by a
change of the inputs inside each state: the probabilities at the end of the step, summed over the
inputs, are those of `Σ_u T_u (p · u)`. The change of the inputs neither creates nor loses
probability, wherever the denominators of a state that is reached are at least `tiny`.

## Inputs
* `tiny` – bound that keeps a denominator off zero
* `T` – per input, the matrix at the end of the step
* `OT` – per input, the matrix over the step
* `W` – weights of the change of the inputs
* `f` – share of every input of a free driver
* `l` – largest share of every input in every state
* `p` – probabilities at the start
* `s` – state

## Hypotheses
* `tiny_pos` – `tiny` is positive
* `large` – for every input with probability in the moved state `s`, the denominator is at least
  `tiny`

## Conclusion
* the state keeps the probability that the chains of the inputs move to it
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

/-- The sum that CORA.cpp folds from the last term. -/
private theorem MarkovChain.aux_foldr_sum (g : Fin m → ℝ) :
    (List.finRange m).foldr (fun k acc => addUp (g k) acc) (zero : ℝ) = ∑ k, g k := by
  rw [Fin.sum_univ_def, List.sum_eq_foldr, List.foldr_map]
  rfl

/-- The move of the states is the product with the matrix of the input. -/
private theorem MarkovChain.aux_move (M : Fin m → Fin N → Fin N → ℝ) (p : Fin N → Fin m → ℝ)
    (s : Fin N) (u : Fin m) : -- --- CONCL ---
    (MarkovChain.step_moveFloat M p)[s][u] = ∑ j, M u s j * p j u := by -- --- PROOF ---
  -- the entry of the vector is its fold
  have entry : (MarkovChain.step_moveFloat M p)[s][u]
      = (List.finRange N).foldl (fun sum j => sum + M u s j * p j u) 0 := by
    simp [MarkovChain.step_moveFloat, Fin.getElem_fin, Vector.getElem_ofFn]
    rfl
  rw [entry, Fin.sum_univ_def, List.sum_eq_foldl, List.foldl_map]


-- =======================================  MAIN THEOREM  ======================================= --

theorem MarkovChain.driveStepFloat_keeps {tiny : ℝ} (T OT : Fin m → Fin N → Fin N → ℝ)
    (W : Fin m → Fin m → ℝ) (f : Fin m → ℝ) (l p : Fin N → Fin m → ℝ) (s : Fin N)
    (tiny_pos : 0 < tiny)
    (large : ∀ j, (∑ i, T j s i * p i j) ≠ 0 →
      tiny ≤ ∑ k, (MarkovChain.step_sharesFloat f (l s))[k] * W k j) : -- --- CONCL ---
    ∑ i : Fin m, (MarkovChain.driveStepFloat tiny T OT W f l p).2[s][i]
      = ∑ j : Fin m, ∑ i, T j s i * p i j := by -- --- PROOF ---
  -- the shares, the denominators and what the state receives
  let a : Fin m → ℝ := fun k => (MarkovChain.step_sharesFloat f (l s))[k]
  let e : Fin m → ℝ := fun j => ∑ i, T j s i * p i j
  let d : Fin m → ℝ := fun j => max (∑ k, a k * W k j) tiny
  -- the new probability of every input
  have new : ∀ i : Fin m, (MarkovChain.driveStepFloat tiny T OT W f l p).2[s][i]
      = a i * ∑ j, e j / d j * W i j := fun i => by
    simp only [MarkovChain.driveStepFloat, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta,
      MarkovChain.aux_foldr_sum]
    refine congrArg (a i * ·) (Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg (· / d j * W i j) (MarkovChain.aux_move T p s j)
  -- every input's probability is passed on in full
  have whole : ∀ j, e j / d j * ∑ i, a i * W i j = e j := fun j => by
    by_cases he : e j = 0
    · rw [he, zero_div, zero_mul]
    · have hd : d j = ∑ k, a k * W k j := max_eq_left (large j he)
      have ne : ∑ k, a k * W k j ≠ 0 := (tiny_pos.trans_le (large j he)).ne'
      rw [hd, div_mul_cancel₀ _ ne]
  -- exchange the two sums
  calc ∑ i : Fin m, (MarkovChain.driveStepFloat tiny T OT W f l p).2[s][i]
      = ∑ i, ∑ j, e j / d j * (a i * W i j) := Finset.sum_congr rfl fun i _ => by
        rw [new i, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j, e j / d j * ∑ i, a i * W i j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
    _ = ∑ j, e j := Finset.sum_congr rfl fun j _ => whole j

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
