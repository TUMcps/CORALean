module

public import CORALean.DiscrDynamics.MarkovChain.Operations.RoadShift
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Moving a column keeps the probability and shifts it

At the reals, the moved column holds the same total probability, provided the states fill whole
rows of positions (`N = k · positions + 1`, so that every target exists), and each state that
stays on the road gets what the state `shift` positions behind it held.

## Inputs
* `positions` – number of positions
* `shift` – how many positions the column moves
* `p` – the column

## Hypotheses
* `hN` – every target is a state

## Conclusion
* the total is kept, and a state that stays gets the entry behind it
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {N : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The fold over the states is the sum of the entries that move to `t`. -/
private theorem aux_fold (p : Fin N → ℝ) (c : Fin N → Prop) [DecidablePred c] : -- --- CONCL ---
    (List.finRange N).foldl (fun acc s => if c s then acc + p s else acc) 0 =
      ∑ s, if c s then p s else 0 := by -- --- PROOF ---
  have h : ∀ (l : List (Fin N)) (a : ℝ), l.foldl (fun acc s => if c s then acc + p s else acc) a =
      a + (l.map fun s => if c s then p s else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      intro a
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      split_ifs <;> ring
  rw [h, zero_add, Fin.sum_univ_def]


-- =======================================  MAIN THEOREM  ======================================= --

/-- The total probability is kept, and a state that stays gets the entry behind it. -/
theorem MarkovChain.shiftColumn_keeps (positions shift : ℕ) (p : Fin N → ℝ)
    (hN : ∀ s : Fin N, MarkovChain.step_roadTarget positions shift s.val < N) : -- --- CONCL ---
    (∑ t, MarkovChain.shiftColumn (· + ·) 0 positions shift p t = ∑ s, p s) ∧
    (∀ s t : Fin N, 0 < s.val → (s.val - 1) % positions + shift < positions →
      t.val = s.val + shift →
      MarkovChain.shiftColumn (· + ·) 0 positions shift p t = p s) := by -- --- PROOF ---
  have hf : ∀ t, MarkovChain.shiftColumn (· + ·) 0 positions shift p t =
      ∑ s : Fin N, if MarkovChain.step_roadTarget positions shift s.val = t.val then p s else 0 :=
    fun t => aux_fold p _
  constructor
  · simp_rw [hf]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single ⟨_, hN s⟩]
    · simp
    · intro t _ ht
      exact if_neg fun h => ht (Fin.ext h.symm)
    · simp
  -- only state `s` moves to the state `shift` positions ahead
  · intro s t hs hstay ht
    rw [hf, Finset.sum_eq_single s]
    · exact if_pos (by simp [MarkovChain.step_roadTarget, hs, hstay, ht])
    · intro q _ hq
      refine if_neg fun h => hq (Fin.ext ?_)
      unfold MarkovChain.step_roadTarget at h
      split_ifs at h <;> omega
    · simp

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
