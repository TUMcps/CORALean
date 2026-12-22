module

public import CORALean.ContSet.PolyZonotope.Float.Definitions.ContainsAt
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MtimesPoint
public import CORALean.ContSet.Interval.Float.Theorems.MtimesOuter
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter

@[expose] public section

/-!
# The matrix image of a point at the same factor values

`mtimes_point` with the error box: the image of the point of `pZ` at `a`, `β` is the point of the
stored image at the same `a`, `β`, the rounding and the image of the error in its box.

## Inputs
* `M` – matrix
* `pZ` – polynomial zonotope
* `a` – values of the dependent factors
* `β` – values of the independent factors
* `x` – point

## Hypotheses
* `ha` – the factors are in the unit box
* `hx` – the point is the set's at `a` and `β`

## Conclusion
* the image of the point is the image set's at `a` and `β`
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.containsAt_mtimes (M : Mat 𝕋 m n) {pZ : PolyZonotope (Vec 𝕋 n)}
    {a : Fin pZ.p → ℝ} {β : Fin pZ.q → ℝ} {x : Vec ℝ n} (ha : ∀ k, |a k| ≤ 1)
    (hx : pZ.ContainsAt a β x) : -- --- CONCL ---
    (PolyZonotope.mtimes M pZ).ContainsAt a β (toRealMat M *ᵥ x) := by -- --- PROOF ---
  obtain ⟨hβ, e, he, hx⟩ := hx
  obtain ⟨r, hr, hxr⟩ := PolyZonotope.mtimes_point M pZ ha hβ (x := x - e) fun i => by
    rw [Pi.sub_apply, hx i]; ring
  refine ⟨hβ, toRealMat M *ᵥ e + r, Interval.plus_outer _ _ ⟨_, Interval.mtimes_outer M _
    ⟨e, he, rfl⟩, r, hr, rfl⟩, fun i => ?_⟩
  have h := hxr i
  rw [Matrix.mulVec_sub, Pi.sub_apply] at h
  show (toRealMat M *ᵥ x) i = toReal ((PolyZonotope.mtimes M pZ).c i)
    + (∑ l : Fin pZ.h, toReal ((PolyZonotope.mtimes M pZ).G l i)
      * Real.PolyZonotope.monomial pZ.E a l)
    + (∑ j : Fin pZ.q, toReal ((PolyZonotope.mtimes M pZ).GI j i) * β j)
    + ((toRealMat M *ᵥ e) i + r i)
  linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
