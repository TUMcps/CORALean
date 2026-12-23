module

public import CORALean.ContSet.Conversion.Float.Theorems.PolyZonotopeZonotopeFoldContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.PolyZonotope.Float.Operations.IsIntersectingHPolytope
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesOuter

@[expose] public section

/-!
# A `false` from `PolyZonotope.isIntersectingHPolytope` proves the sets apart

The enclosing zonotope holds the set (`PolyZonotope.zonotopeFold_contains`), the box of its image
the value of every row. So a row whose value misses the box is met by no point.

## Inputs
* `pZ` – the polynomial zonotope
* `P` – the polytope, its rows as stored
* `tol` – tolerance of the equalities

## Hypotheses
* `h` – test returns false

## Conclusion
* no point of `pZ` meets every inequality of `P` and every equality within `tol`; so with `tol ≥ 0`
  none lies in the polytope of the rows
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A row's value at a point lies in its range. -/
private theorem PolyZonotope.aux_row {m : ℕ} (A : Mat 𝕋 m n) {pZ : PolyZonotope (Vec 𝕋 n)}
    {x : Vec ℝ n} (hx : x ∈ pZ.toSet) (i : Fin m) : -- --- CONCL ---
    toReal ((PolyZonotope.step_rowBox A pZ.zonotopeFold).inf i) ≤ (toRealMat A *ᵥ x) i ∧
      (toRealMat A *ᵥ x) i
        ≤ toReal ((PolyZonotope.step_rowBox A pZ.zonotopeFold).sup i) := by -- --- PROOF ---
  have h := Zonotope.interval_contains _ (Zonotope.mtimes_outer A _
    ⟨x, PolyZonotope.zonotopeFold_contains pZ hx, rfl⟩) i
  exact ⟨h.1, h.2⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.isIntersectingHPolytope_sound {pZ : PolyZonotope (Vec 𝕋 n)}
    {P : HPolytope 𝕋 (Vec 𝕋 n)} {tol : 𝕋}
    (h : pZ.isIntersectingHPolytope P tol = false) : -- --- CONCL ---
    ∀ x ∈ pZ.toSet, ¬((∀ i, (toRealMat P.A *ᵥ x) i ≤ toReal (P.b i)) ∧
      ∀ i, |(toRealMat P.Ae *ᵥ x) i - toReal (P.be i)| ≤ toReal tol) := by -- --- PROOF ---
  rintro x hx ⟨hA, hAe⟩
  simp only [PolyZonotope.isIntersectingHPolytope, Bool.not_eq_false', Bool.or_eq_true,
    List.any_eq_true] at h
  rcases h with ⟨i, -, h⟩ | ⟨i, -, h | h⟩
  -- an inequality, an equality from below, one from above
  · linarith [toReal_lt_of_ltStrict h, hA i, (PolyZonotope.aux_row P.A hx i).1]
  · linarith [toReal_lt_of_ltStrict h, (abs_le.1 (hAe i)).1, (PolyZonotope.aux_row P.Ae hx i).1,
      (abs_le.1 (hAe i)).2,
      subDown_le_sub ((PolyZonotope.step_rowBox P.Ae pZ.zonotopeFold).inf i) tol]
  · linarith [toReal_lt_of_ltStrict h, (abs_le.1 (hAe i)).1, (PolyZonotope.aux_row P.Ae hx i).2,
      add_le_addUp ((PolyZonotope.step_rowBox P.Ae pZ.zonotopeFold).sup i) tol]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
