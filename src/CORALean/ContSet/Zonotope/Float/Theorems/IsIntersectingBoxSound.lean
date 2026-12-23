module

public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Zonotope.Float.Operations.IsIntersectingBox

@[expose] public section

/-!
# A `false` from `Zonotope.isIntersectingBox` proves a zonotope and a box apart

The box of `Z` holds `Z`. In the coordinate that the test found, it lies strictly beyond `S` widened
by `tol`, and the ends of `S` are widened outward.

## Inputs
* `Z` – the zonotope
* `S` – the box
* `tol` – the tolerance

## Hypotheses
* `h` – test returns false

## Conclusion
* every point of `Z` and point of `S` differ in some coordinate by more than `tol`; so with
  `tol ≥ 0` the sets have no common point
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.isIntersectingBox_sound {Z : Zonotope (Vec 𝕋 n)} {S : Interval (Vec 𝕋 n)} {tol : 𝕋}
    (h : Z.isIntersectingBox S tol = false) : -- --- CONCL ---
    ∀ x ∈ Z.toSet, ∀ x' ∈ S.toSet, ∃ i, toReal tol < |x i - x' i| := by -- --- PROOF ---
  intro x hx x' hx'
  simp only [Zonotope.isIntersectingBox, Bool.not_eq_false', List.any_eq_true, Bool.or_eq_true] at h
  obtain ⟨i, -, h⟩ := h
  have h1 : toReal ((Zonotope.interval Z).inf i) ≤ x i := (Zonotope.interval_contains Z hx i).1
  have h2 : x i ≤ toReal ((Zonotope.interval Z).sup i) := (Zonotope.interval_contains Z hx i).2
  have h3 : toReal (S.inf i) ≤ x' i := (hx' i).1
  have h4 : x' i ≤ toReal (S.sup i) := (hx' i).2
  -- `Z` above `S`, or below
  refine ⟨i, h.elim (fun h => ?_) fun h => ?_⟩
  · have := toReal_lt_of_ltStrict h
    exact lt_of_lt_of_le (by linarith [add_le_addUp (S.sup i) tol]) (le_abs_self _)
  · have := toReal_lt_of_ltStrict h
    exact lt_of_lt_of_le (by linarith [subDown_le_sub (S.inf i) tol]) (neg_le_abs _)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
