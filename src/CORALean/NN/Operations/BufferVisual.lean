module

public import Mathlib.Data.Nat.Notation

@[expose] public section

/-!
# The visual data of the replay buffer after storing a trajectory

A trajectory of a later episode starts a new entry, any other continues the last one.

## Inputs
* `α` – type of a row
* `eps` – per entry its episode and rows
* `episode` – episode of the trajectory
* `rows` – the trajectory

## Output
* the entries after storing
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

def NeuralNetwork.bufferVisual {α : Type} (eps : List (ℕ × List α)) (episode : ℕ) (rows : List α) :
    List (ℕ × List α) :=
  match eps.getLast? with
  | none => [(episode, rows)]
  | some last =>
    if last.1 < episode then
      eps ++ [(episode, rows)]
    else
      eps.dropLast ++ [(last.1, last.2 ++ rows)]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
