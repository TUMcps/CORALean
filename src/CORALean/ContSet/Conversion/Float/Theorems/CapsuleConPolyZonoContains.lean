module

public import CORALean.ContSet.InflatedContSet.Theorems.Basic
public import CORALean.ContSet.Conversion.Float.Theorems.EllipsoidConPolyZonoOfFactorContains
public import CORALean.ContSet.ConPolyZono.Float.Theorems.PlusOuter
public import CORALean.ContSet.Conversion.Float.Operations.Capsule_to_ConPolyZono
public import CORALean.ContSet.Conversion.Float.Theorems.Basic
public import CORALean.ContSet.Conversion.Float.Theorems.CapsuleToSetSubsetSegmentAddBall
public import CORALean.ContSet.Conversion.Float.Theorems.EllipsoidConPolyZonoContains

@[expose] public section

/-!
# A capsule lies in its constrained polynomial zonotope, over a floating-point scalar

The capsule lies in its segment plus its ball (`Capsule.toSet_subset_segment_add_ball`), each
conversion encloses its part, and the sum encloses theirs.

## Inputs
* `C` – capsule

## Hypotheses
* none

## Conclusion
* capsule is contained in its constrained polynomial zonotope
-/

-- Authors:       Claude Opus 5.5
-- Written:       02-October-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Capsule.conPolyZono_contains (C : Capsule 𝕋 n) : -- --- CONCL ---
    C.toSet ⊆ C.conPolyZono.toSet := by -- --- PROOF ---
  -- the exact ball `{r u}` lies in the conversion with the factor `r I`
  have hball : (Real.Ellipsoid.ofFactor (toReal C.r • (1 : Mat ℝ n n)) 0).toSet
      ⊆ (Ellipsoid.conPolyZonoOfFactor (diagonalBlock fun _ => C.r) (fun _ => zero)
          (Interval.origin n)).toSet := by
    intro x hx
    rw [Real.Ellipsoid.toSet_ofFactor] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    have h0 : (0 : Vec ℝ n) ∈ (Interval.origin n : Interval (Vec 𝕋 n)).toSet := by
      rw [Interval.origin_exact]
      exact Set.mem_singleton 0
    refine InflatedContSet.nominalSet_subset_toSet h0
      (Ellipsoid.conPolyZonoOfFactor_contains _ _ _ ⟨u, hu, ?_⟩)
    have hF : toRealMat (diagonalBlock fun _ : Fin n => C.r) = toReal C.r • (1 : Mat ℝ n n) := by
      ext i j
      rw [toRealMat, toReal_diagonalBlock, Matrix.smul_one_eq_diagonal]
      rfl
    have hz : toRealVec (fun _ : Fin n => (zero : 𝕋)) = 0 := funext fun _ => toReal_zero
    rw [hF, hz]
  exact subset_trans C.toSet_subset_segment_add_ball (subset_trans
    (Set.add_subset_add (Zonotope.conPolyZono_contains _) hball) (ConPolyZono.plus_outer _ _))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
