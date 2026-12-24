module

public import CORALean.Global.VertexTensor
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Filling up the vertices of a batch keeps them

Every member of `vertexTensor` has as many rows as the longest list, and its rows that are not NaN
are the member's vertices.

## Inputs
* `α` – type of the vertices
* `members` – vertex list of every member
* `i` – a member

## Hypotheses
* `hi` – `i` is a member

## Conclusion
* the member has the length of the longest list and its own vertices
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A maximum taken from the left is at least its start and every entry. -/
private theorem aux_le_foldl (l : List ℕ) (s : ℕ) : -- --- CONCL ---
    s ≤ l.foldl max s ∧ ∀ x ∈ l, x ≤ l.foldl max s := by -- --- PROOF ---
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (max s a)
    refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx


-- =======================================  MAIN THEOREM  ======================================= --

theorem vertexTensor_exact {α : Type} (members : List (List α)) {i : ℕ}
    (hi : i < members.length) : -- --- CONCL ---
    ∃ h : i < (vertexTensor members).length,
      (vertexTensor members)[i].length = (members.map List.length).foldl max 0 ∧
        {v | some v ∈ (vertexTensor members)[i]} = {v | v ∈ members[i]} := by -- --- PROOF ---
  have hp : members[i].length ≤ (members.map List.length).foldl max 0 :=
    (aux_le_foldl _ 0).2 _ (List.mem_map_of_mem (List.getElem_mem hi))
  refine ⟨by simpa [vertexTensor] using hi, ?_⟩
  simp only [vertexTensor, List.getElem_map]
  generalize members[i] = V at *
  cases hV : V.getLast? with
  | none =>
    -- no vertex, only rows of NaN
    rw [List.getLast?_eq_none_iff] at hV
    simp [hV]
  | some v =>
    have hv : v ∈ V := List.mem_of_getLast? hV
    refine ⟨by simp only [List.length_append, List.length_map, List.length_replicate]; omega, ?_⟩
    ext w
    simp only [Set.mem_setOf_eq, List.mem_append, List.mem_map, List.mem_replicate,
      Option.some.injEq, exists_eq_right]
    exact ⟨fun h => h.elim id fun h => h.2 ▸ hv, Or.inl⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
