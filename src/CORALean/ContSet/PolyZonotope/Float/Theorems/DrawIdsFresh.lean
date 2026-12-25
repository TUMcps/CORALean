module

public import CORALean.ContSet.PolyZonotope.Float.Operations.DrawIds
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# A drawn identifier is new

Whatever the sequence of draws and reservations, no identifier is drawn twice, and none that was
reserved before is drawn.

## Inputs
* `top` – the counter at the start
* `requests` – the draws and the reservations

## Hypotheses
* none

## Conclusion
* the drawn identifiers are pairwise distinct, lie above the counter, and after a reservation none
  of the reserved ones is drawn
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A reservation only raises the counter, to at least every reserved identifier. -/
private lemma aux_foldl_max (ids : List ℤ) (top : ℤ) : -- --- CONCL ---
    top ≤ ids.foldl max top ∧ ∀ x ∈ ids, x ≤ ids.foldl max top := by -- --- PROOF ---
  induction ids generalizing top with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hge, hall⟩ := ih (max top a)
    refine ⟨le_trans (le_max_left _ _) hge, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right _ _) hge
    · exact hall x hx

/-- The drawn identifiers lie above the counter and are pairwise distinct. -/
private lemma aux_above (requests : List (ℕ ⊕ List ℤ)) (top : ℤ) : -- --- CONCL ---
    (∀ x ∈ (PolyZonotope.drawIds top requests).flatten, top < x) ∧
      (PolyZonotope.drawIds top requests).flatten.Nodup := by -- --- PROOF ---
  induction requests generalizing top with
  | nil => simp [PolyZonotope.drawIds]
  | cons r rest ih =>
    cases r with
    | inl n =>
      -- the block `top + 1 … top + n`, then only identifiers above it
      obtain ⟨hgt, hnd⟩ := ih (top + n)
      have hblock : ∀ x ∈ (List.range n).map (fun i : ℕ => top + 1 + i),
          top < x ∧ x ≤ top + n := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        rw [List.mem_range] at hi
        omega
      simp only [PolyZonotope.drawIds, List.flatten_cons, List.mem_append]
      refine ⟨fun x hx => ?_, List.nodup_append.2 ⟨?_, hnd, fun a ha b hb hab => ?_⟩⟩
      · rcases hx with hx | hx
        · exact (hblock x hx).1
        · exact lt_of_le_of_lt (by omega) (hgt x hx)
      · exact List.nodup_range.map fun i j h => by omega
      · exact absurd (hab ▸ hgt b hb) (not_lt.2 (hab ▸ (hblock a ha).2))
    | inr ids =>
      obtain ⟨hgt, hnd⟩ := ih (ids.foldl max top)
      simp only [PolyZonotope.drawIds, List.flatten_cons, List.nil_append]
      exact ⟨fun x hx => lt_of_le_of_lt (aux_foldl_max ids top).1 (hgt x hx), hnd⟩


-- =======================================  MAIN THEOREM  ======================================= --

/-- No identifier is drawn twice, and none that was reserved before. -/
theorem PolyZonotope.drawIds_fresh (top : ℤ) (requests : List (ℕ ⊕ List ℤ)) : -- --- CONCL ---
    (PolyZonotope.drawIds top requests).flatten.Nodup ∧
      (∀ x ∈ (PolyZonotope.drawIds top requests).flatten, top < x) ∧
      ∀ before ids after, requests = before ++ .inr ids :: after →
        ∀ x ∈ ((PolyZonotope.drawIds top requests).drop before.length).flatten,
          x ∉ ids := by -- --- PROOF ---
  refine ⟨(aux_above requests top).2, (aux_above requests top).1, ?_⟩
  intro before ids after h x hx hmem
  subst h
  induction before generalizing top with
  | nil =>
    simp only [List.nil_append, List.length_nil, List.drop_zero, PolyZonotope.drawIds,
      List.flatten_cons] at hx
    exact absurd ((aux_above after _).1 x hx) (not_lt.2 ((aux_foldl_max ids top).2 x hmem))
  | cons r rest ih =>
    cases r <;> exact ih _ (by simpa [PolyZonotope.drawIds] using hx)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
