module

public import CORALean.ContSet.Conversion.Float.Theorems.EllipsoidConPolyZonoOfFactorContains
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
over; an uncertified one is zero, and the nominal ellipsoid's offset from its center lies in the
box `q ± sqrt(diag(Q))` added to the error box (`abs_sub_le_boxRadius`). Outer either way.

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
  by_cases hok : Ellipsoid.isOuterFactor E.Q (Ellipsoid.outerFactor E.Q) = true
  · -- certified: `G Gᵀ ⪰ Q` dominates the nominal shape, and the error box is carried over
    refine mono_subset (fun x hx => ?_) (by
      change E.I_error.toSet ⊆ (if Ellipsoid.isOuterFactor E.Q (Ellipsoid.outerFactor E.Q)
        then E.I_error else _ : Interval (Vec 𝕋 n)).toSet
      rw [if_pos hok])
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
    refine Ellipsoid.conPolyZonoOfFactor_contains _ _ _ ?_
    rw [if_pos hok]
    exact hx'
  · -- uncertified: the center, and the offset in the box beside the error box
    rintro _ ⟨x, hx, e, he, rfl⟩
    have hbox : x - toRealVec E.q
        ∈ (Interval.symmetric (Ellipsoid.boxRadius 64 E)).toSet := by
      rw [Interval.mem_vec_iff]
      intro i
      have h := Ellipsoid.abs_sub_le_boxRadius hx 64 i
      simp only [Interval.symmetric, Pi.neg_apply, toReal_neg', Pi.sub_apply, toRealVec]
      exact abs_le.mp h
    have hc : toRealVec E.q ∈ nominalSet E.conPolyZono :=
      Ellipsoid.conPolyZonoOfFactor_contains _ _ _ ⟨0, by rw [norm₂_zero]; exact zero_le_one,
        by rw [Matrix.mulVec_zero, add_zero]⟩
    refine ⟨toRealVec E.q, hc, e + (x - toRealVec E.q), ?_, by abel⟩
    change _ ∈ (if Ellipsoid.isOuterFactor E.Q (Ellipsoid.outerFactor E.Q)
      then E.I_error else _ : Interval (Vec 𝕋 n)).toSet
    rw [if_neg hok]
    exact Interval.plus_outer _ _ ⟨e, he, _, hbox, rfl⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
