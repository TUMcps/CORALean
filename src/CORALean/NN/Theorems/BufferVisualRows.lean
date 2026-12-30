module

public import CORALean.NN.Operations.BufferVisual
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Storing a trajectory appends its rows to the visual data

## Inputs
* `α` – type of a row
* `eps` – per entry its episode and rows
* `episode` – episode of the trajectory
* `rows` – the trajectory

## Hypotheses
none

## Conclusion
* the rows of all entries are the old ones followed by the trajectory
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

theorem NeuralNetwork.bufferVisual_rows {α : Type} (eps : List (ℕ × List α)) (episode : ℕ)
    (rows : List α) : -- --- CONCL ---
    (NeuralNetwork.bufferVisual eps episode rows).flatMap Prod.snd =
      eps.flatMap Prod.snd ++ rows := by -- --- PROOF ---
  unfold NeuralNetwork.bufferVisual
  rcases h : eps.getLast? with _ | last
  · simp [List.getLast?_eq_none_iff.mp h]
  -- the last entry, split off
  have e : eps = eps.dropLast ++ [last] := by
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
    simp
  simp only
  split_ifs
  · simp
  · conv_rhs => rw [e]
    simp

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
