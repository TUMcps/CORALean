module

public import CORALean.NN.Operations.BufferStore
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.List.Induction
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The replay buffer holds the last rows at their places in the ring

## Inputs
* `α` – type of a row
* `capacity` – number of slots
* `position` – where the next row goes
* `size` – number of rows held
* `slots` – the slots
* `rows` – the new rows
* `i` – a new row

## Hypotheses
* `hs` – there are `capacity` slots
* `hi` – the row exists
* `hl` – fewer than `capacity` rows follow it

## Conclusion
* row `i` stands in slot `(position + i) % capacity`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Writing at most as many rows as slots, each stays where it is written. -/
private theorem aux_written {α : Type} {capacity : ℕ} {slots : List α} (start : ℕ)
    (l : List α) (hs : slots.length = capacity) (hl : l.length ≤ capacity) (j : ℕ)
    (hj : j < l.length) : -- --- CONCL ---
    (l.foldl (fun b r => (b.1.set (b.2 % capacity) r, b.2 + 1))
      (slots, start)).1[(start + j) % capacity]? = some l[j] := by -- --- PROOF ---
  set step : List α × ℕ → α → List α × ℕ :=
    fun b r => (b.1.set (b.2 % capacity) r, b.2 + 1) with hstep
  -- the running index and the number of slots
  have inv : ∀ l : List α,
      (l.foldl step (slots, start)).2 =
          start + l.length ∧
        (l.foldl step (slots, start)).1.length =
          capacity := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp [hs]
    | append_singleton l r ih =>
      simp only [hstep, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_set,
        List.length_append, List.length_singleton]
      exact ⟨by rw [ih.1]; omega, ih.2⟩
  induction l using List.reverseRecOn generalizing j with
  | nil => simp at hj
  | append_singleton l r ih =>
    rw [List.length_append, List.length_singleton] at hl hj
    simp only [hstep, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← hstep]
    rw [(inv l).1]
    have hc : 0 < capacity := by omega
    -- the row just written, or an earlier one that it does not overwrite
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · have ne : (start + l.length) % capacity ≠ (start + j) % capacity := by
        intro e
        have m : j ≡ l.length [MOD capacity] := Nat.ModEq.add_left_cancel' start e.symm
        have d := (Nat.modEq_iff_dvd' h.le).mp m
        have := Nat.le_of_dvd (by omega) d
        omega
      rw [List.getElem?_set_ne ne, List.getElem_append_left h]
      exact ih (by omega) j h
    · subst h
      rw [List.getElem?_set_self (by rw [(inv l).2]; exact Nat.mod_lt _ hc)]
      simp


-- =======================================  MAIN THEOREM  ======================================= --

theorem NeuralNetwork.bufferStore_holds {α : Type} {capacity position size : ℕ}
    {slots rows : List α} (hs : slots.length = capacity) (i : ℕ) (hi : i < rows.length)
    (hl : rows.length - i ≤ capacity) : -- --- CONCL ---
    (NeuralNetwork.bufferStore capacity slots position size rows).1[(position + i) % capacity]? =
      some rows[i] := by -- --- PROOF ---
  set skipped := rows.length - min rows.length capacity with hk
  have hsk : skipped ≤ i := by omega
  have hlen : (rows.drop skipped).length ≤ capacity := by
    rw [List.length_drop]
    omega
  -- row `i` is the row `i - skipped` of those written
  have h := aux_written (position + skipped) (rows.drop skipped) hs hlen (i - skipped)
    (by rw [List.length_drop]; omega)
  rw [List.getElem_drop] at h
  have e : position + skipped + (i - skipped) = position + i := by omega
  have e' : skipped + (i - skipped) = i := by omega
  simp only [e, e'] at h
  exact h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
