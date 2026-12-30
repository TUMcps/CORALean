module

public import Mathlib.Data.Nat.Notation

@[expose] public section

/-!
# What the replay buffer holds after storing transitions

The buffer is a ring of `capacity` slots. Of `N` new rows the last `min N capacity` are written,
one after the other from the position that the first of them has in the ring.

## Inputs
* `α` – type of a row
* `capacity` – number of slots
* `slots` – the slots
* `position` – where the next row goes
* `size` – number of rows held
* `rows` – the new rows

## Output
* the slots, the position and the size after storing
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

def NeuralNetwork.bufferStore {α : Type} (capacity : ℕ) (slots : List α) (position size : ℕ)
    (rows : List α) : List α × ℕ × ℕ :=
  -- the rows that survive, and the running slot index of the first
  let skipped := rows.length - min rows.length capacity
  let written := (rows.drop skipped).foldl
    (fun b r => (b.1.set (b.2 % capacity) r, b.2 + 1)) (slots, position + skipped)
  (written.1, (position + rows.length) % capacity, min capacity (size + rows.length))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
