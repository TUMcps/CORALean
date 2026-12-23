module

public import CORALean.ContSet.PolyZonotope.Real.Operations.Combinations
public import CORALean.ContSet.PolyZonotope.Real.Theorems.LinCombOuter
public import CORALean.Global.ConvexHullBySegments

@[expose] public section

/-!
# `PolyZonotope.combinations` holds the combinations of so many points

Each round holds every segment between two points of the round before
(`PolyZonotope.linComb_outer`). A set without independent generators gets none.

## Inputs
* `pZ` – polynomial zonotope
* `points` – number of points

## Hypotheses
* none

## Conclusion
* the hull of at most `points` points of the set is in the result, and the result has no independent
  generator where the set has none
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

variable {α : Type} [AddCommGroup α] [Module ℝ α]


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.combinations_outer (pZ : PolyZonotope α) (points : ℕ) : -- --- CONCL ---
    (∀ u : Finset α, (u : Set α) ⊆ pZ.toSet → u.card ≤ points →
      convexHull ℝ (u : Set α) ⊆ (pZ.combinations points).toSet) ∧
      (pZ.q = 0 → (pZ.combinations points).q = 0) := by -- --- PROOF ---
  set f : PolyZonotope α → PolyZonotope α := fun S => S.linComb S with hf
  refine ⟨fun u hu hcard => ?_, fun hq => ?_⟩
  · refine convexHull_subset_of_segments (T := fun r => (f^[r] pZ).toSet) (fun r y hy z hz => ?_) hu
      (hcard.trans (Nat.le_pow_clog one_lt_two _))
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    show _ ∈ (f^[r + 1] pZ).toSet
    rw [Function.iterate_succ_apply']
    exact PolyZonotope.linComb_outer _ _ ⟨y, hy, z, hz, a, ⟨ha, by linarith⟩,
      by rw [show 1 - a = b by linarith]⟩
  · have h : ∀ r, (f^[r] pZ).q = 0 := fun r => by
      induction r with
      | zero => exact hq
      | succ r ih =>
        rw [Function.iterate_succ_apply']
        show (f^[r] pZ).q + (f^[r] pZ).q = 0
        rw [ih]
    exact h _

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
