module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# Segments between two points, taken `r` times, hold the combinations of `2 ^ r` points

If `T (r + 1)` holds every segment between two points of `T r`, then `T r` holds the hull of every
`2 ^ r` points of `T 0`: split them in halves, whose hulls are in `T (r - 1)`, and join these.

## Inputs
* `T` – sets, one per round
* `r` – round
* `u` – points

## Hypotheses
* `hT` – each round holds the segments of the one before
* `hu` – the points are in the first set
* `hcard` – there are at most `2 ^ r` of them

## Conclusion
* the hull of the points is in the set of the round
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {E : Type*} [AddCommGroup E] [Module ℝ E]


-- =======================================  MAIN THEOREM  ======================================= --

theorem convexHull_subset_of_segments {T : ℕ → Set E}
    (hT : ∀ r, ∀ y ∈ T r, ∀ z ∈ T r, segment ℝ y z ⊆ T (r + 1)) {r : ℕ} {u : Finset E}
    (hu : (u : Set E) ⊆ T 0) (hcard : u.card ≤ 2 ^ r) : -- --- CONCL ---
    convexHull ℝ (u : Set E) ⊆ T r := by -- --- PROOF ---
  classical
  induction r generalizing u with
  | zero =>
    rcases Finset.card_le_one_iff_subset_singleton.mp (by simpa using hcard) with ⟨a, ha⟩
    · intro x hx
      rcases Finset.subset_singleton_iff.mp ha with rfl | rfl
      · simp at hx
      · rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hx
        exact hx ▸ hu (by simp)
  | succ r ih =>
    intro x hx
    -- a half of the points, and the rest
    rcases le_or_gt u.card (2 ^ r) with hle | hlt
    · exact hT r x (ih hu hle hx) x (ih hu hle hx) (left_mem_segment ℝ x x)
    obtain ⟨s, hsu, hs⟩ := Finset.exists_subset_card_eq hlt.le
    have hpos : 0 < 2 ^ r := by positivity
    have hrest : (u \ s).card = u.card - 2 ^ r := by rw [Finset.card_sdiff_of_subset hsu, hs]
    rw [← Finset.union_sdiff_of_subset hsu, Finset.coe_union, convexHull_union
      (by rw [Finset.coe_nonempty, ← Finset.card_pos]; omega)
      (by rw [Finset.coe_nonempty, ← Finset.card_pos]; omega), mem_convexJoin] at hx
    obtain ⟨y, hy, z, hz, hxy⟩ := hx
    rw [pow_succ] at hcard
    exact hT r y (ih ((Finset.coe_subset.mpr hsu).trans hu) hs.le hy) z
      (ih ((Finset.coe_subset.mpr Finset.sdiff_subset).trans hu) (by omega) hz) hxy

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
