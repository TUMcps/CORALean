module

public import CORALean.ContSet.PolyZonotope.Float.Operations.Combinations
public import CORALean.ContSet.PolyZonotope.Float.Theorems.Basic
public import CORALean.ContSet.PolyZonotope.Float.Theorems.LinCombOuter
public import CORALean.Global.ConvexHullBySegments

@[expose] public section

/-!
# `PolyZonotope.combinations` holds the combinations of so many points, over a float scalar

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

namespace CORALean.Float

open Pointwise FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.combinations_outer (pZ : PolyZonotope (Vec 𝕋 n)) (points : ℕ)
    : -- --- CONCL ---
    (∀ u : Finset (Vec ℝ n), (u : Set (Vec ℝ n)) ⊆ pZ.toSet →
      u.card ≤ points →
      convexHull ℝ (u : Set (Vec ℝ n)) ⊆ (pZ.combinations points).toSet) ∧
      (pZ.q = 0 → (pZ.combinations points).q = 0) := by -- --- PROOF ---
  set f : PolyZonotope (Vec 𝕋 n) → PolyZonotope (Vec 𝕋 n) := fun S =>
    (S.linComb S).materialise with hf
  refine ⟨fun u hu hcard => ?_, fun hq => ?_⟩
  · refine convexHull_subset_of_segments (T := fun r => (f^[r] pZ).toSet) (fun r y hy z hz => ?_) hu
      (hcard.trans (Nat.le_pow_clog one_lt_two _))
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    show _ ∈ (f^[r + 1] pZ).toSet
    rw [Function.iterate_succ_apply', hf]
    dsimp only
    rw [PolyZonotope.materialise_eq]
    exact PolyZonotope.linComb_outer _ _ ⟨y, hy, z, hz, a, ⟨ha, by linarith⟩,
      by rw [show 1 - a = b by linarith]⟩
  · -- no independent generators: twice none in every round
    have h : ∀ r, (f^[r] pZ).q = 0 := fun r => by
      induction r with
      | zero => exact hq
      | succ r ih =>
        rw [Function.iterate_succ_apply']
        show (f^[r] pZ).q + (f^[r] pZ).q = 0
        rw [ih]
    exact h _

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
