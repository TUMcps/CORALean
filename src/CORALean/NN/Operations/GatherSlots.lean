module

public import Mathlib.Data.Nat.Basic

@[expose] public section

/-!
# The entries that the slots of a window read

CORA.cpp's `aux_window_values`: an index of `x` per slot, `z` in an empty slot (CORA.cpp's `-1`)
and in one that reads beyond `x`.

## Inputs
* `α` – type of the entries
* `n` – number of entries
* `z` – value of an empty slot
* `I` – the slots
* `x` – the entries

## Output
* the entry of every slot
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The entries of `x` that the slots of a window read, `z` in a slot that reads none. -/
def gatherSlots {α : Type} {n : ℕ} (z : α) (I : Array (Option ℕ)) (x : Fin n → α) :
    Fin I.size → α := fun s =>
  match I[s] with
  | some j => if h : j < n then x ⟨j, h⟩ else z
  | none => z

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
