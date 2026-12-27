module

public import CORALean.ContSet.Conversion.Float.Theorems.Basic
public import CORALean.ContSet.Conversion.Float.Theorems.EllipsoidConPolyZonoOfFactorContains
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.ContSet.Conversion.Real.Theorems.EllipsoidConPolyZonoOfFactorToSet
public import CORALean.ContSet.ConPolyZono.Float.ConPolyZono
public import CORALean.ContSet.ConPolyZono.Real.Theorems.RelaxZero
public import CORALean.ContSet.Ellipsoid.Float.Theorems.AbsSubLeBoxRadius
public import CORALean.ContSet.Ellipsoid.Float.Theorems.IsOuterFactorSound
public import CORALean.ContSet.Ellipsoid.Float.Theorems.NominalCenterEq
public import CORALean.ContSet.Ellipsoid.Float.Theorems.NominalDominated
public import CORALean.ContSet.Ellipsoid.Real.Theorems.ToSetOfFactor
public import CORALean.ContSet.Ellipsoid.Real.Theorems.ToSetSubsetOfLe
public import CORALean.ContSet.InflatedContSet.Theorems.MonoSubset
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.Conversion.Float.Operations.Ellipsoid_to_ConPolyZono

@[expose] public section

/-!
# An ellipsoid as a constrained polynomial zonotope, over a floating-point scalar

The nominal part of the conversion is the exact layer's conversion of the stored factor `G`
(`conPolyZonoOfFactor`), the set `{q + G u | ‖u‖₂ ≤ 1}`. A certified factor has `G Gᵀ ⪰ Q`, so
that set contains the nominal ellipsoid (`toSet_subset_of_le`) and the error box is carried
over. Without a certified factor the box `q ± sqrt(diag(Q))` holds the ellipsoid
(`abs_sub_le_boxRadius`), and the conversion of the box the box. Outer either way.

## Inputs
* `E` – ellipsoid

## Hypotheses
* none

## Conclusion
* ellipsoid is contained in its constrained polynomial zonotope
-/

-- Authors:       Claude Opus 5.5
-- Written:       03-October-2026
-- Last update:   18-October-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}

variable [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.conPolyZono_contains (E : Ellipsoid 𝕋 n) : -- --- CONCL ---
    E.toSet ⊆ E.conPolyZono.toSet := by -- --- PROOF ---
  -- the stored factor
  have hG : (Interval.point (Ellipsoid.outerFactor E.Q)).materialiseMat.inf
      = Ellipsoid.outerFactor E.Q := by rw [Interval.materialiseMat_eq]; rfl
  simp only [Ellipsoid.conPolyZono, hG]
  split_ifs with hok
  · -- certified: `G Gᵀ ⪰ Q` dominates the nominal shape, and the error box is carried over
    refine mono_subset (fun x hx => ?_) subset_rfl
    set F : Mat ℝ n n := toRealMat (Ellipsoid.outerFactor E.Q) with hF
    have hle : (F * Fᵀ - (nominal E).ellipsoid.Q).PosSemidef := by
      rcases Ellipsoid.nominal_dominated E with h | h
      · rw [h, sub_zero]
        simpa [conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_self_mul_conjTranspose F
      · simpa [sub_add_sub_cancel] using (Ellipsoid.posSemidef_of_isOuterFactor hok).add h
    have hx' := Real.Ellipsoid.toSet_subset_of_le (E₂ := Real.Ellipsoid.ofFactor F
      (toRealVec E.q)) hle (Ellipsoid.nominal_q E) hx
    rw [Real.Ellipsoid.toSet_ofFactor] at hx'
    exact Ellipsoid.conPolyZonoOfFactor_contains _ _ _ hx'
  · -- not certified: a point is off the center by at most the root of the diagonal
    refine subset_trans ?_ ((Interval.zonotope_contains _).trans (Zonotope.conPolyZono_contains _))
    rintro _ ⟨x, hx, e, he, rfl⟩
    refine Interval.plus_outer _ _ (Set.add_mem_add (fun i => ?_) he)
    have h : _ ≤ x i - toReal (E.q i) ∧ x i - toReal (E.q i) ≤ _ :=
      abs_le.mp (Ellipsoid.abs_sub_le_boxRadius hx 64 i)
    have h1 := subDown_le_sub (E.q i) (Ellipsoid.boxRadius 64 E i)
    have h2 := add_le_addUp (E.q i) (Ellipsoid.boxRadius 64 E i)
    show toReal (subDown (E.q i) (Ellipsoid.boxRadius 64 E i)) ≤ x i
      ∧ x i ≤ toReal (addUp (E.q i) (Ellipsoid.boxRadius 64 E i))
    constructor <;> linarith [h.1, h.2]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
