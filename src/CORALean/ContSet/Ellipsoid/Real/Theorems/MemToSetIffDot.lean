module

public import CORALean.ContSet.Ellipsoid.Real.Theorems.DistPointEqMax

@[expose] public section

/-!
# A point of an ellipsoid, by every direction

An ellipsoid is closed and convex, so a point lies in it iff in no direction it is further out than
the ellipsoid reaches.

## Inputs
* `E` – ellipsoid
* `a` – point

## Hypotheses
* none

## Conclusion
* membership iff `|lᵀ (a - q)| ≤ √(lᵀ Q l)` for every `l`
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Matrix

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.mem_toSet_iff_dot (E : Ellipsoid n) (a : Vec ℝ n) : -- --- CONCL ---
    a ∈ E.toSet ↔ ∀ l : Vec ℝ n, |l ⬝ᵥ (a - E.q)| ≤ √(l ⬝ᵥ (E.Q *ᵥ l)) := by -- --- PROOF ---
  constructor
  · intro ha l
    have h1 := (E.dist_point_eq_max a).2 ha l
    have h2 := (E.dist_point_eq_max a).2 ha (-l)
    simp only [neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg] at h2
    rw [dotProduct_sub, abs_le]
    constructor <;> linarith
  · intro h
    by_contra ha
    -- outside, some direction is exceeded
    obtain ⟨d, hd, -, ⟨l, -, hl⟩, -⟩ := (E.dist_point_eq_max a).1 ha
    have := (abs_le.mp (h l)).2
    rw [dotProduct_sub] at this
    linarith

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
