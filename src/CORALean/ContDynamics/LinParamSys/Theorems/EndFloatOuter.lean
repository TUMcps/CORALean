module

public import CORALean.ContDynamics.LinParamSys.Definitions.StepSeriesEncloses
public import CORALean.ContDynamics.LinParamSys.Operations.EndFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.MemMatZonoTimesFloat
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MemPointMat

@[expose] public section

/-!
# The end of a step without an input lies in `endFloat`

`e^P z = (E + mid) z + (F - mid) z` for the split `e^P = E + F` of the series.

## Inputs
* `S` – series
* `P` – matrix of the step
* `Z` – start set
* `z` – start

## Hypotheses
* `h` – the series encloses the exponential of `P`
* `hz` – start in the set

## Conclusion
* `e^P z` lies in the computed set
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic NormedSpace Matrix ContSet ContSetLike
open scoped Pointwise

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.StepSeries.Encloses.endFloat_outer {S : LinParamSys.StepSeries 𝕋 n}
    {P : Mat ℝ n n} (h : S.Encloses P) {Z : Zonotope (Vec 𝕋 n)} {z : Vec ℝ n} (hz : z ∈ Z.toSet)
    : -- --- CONCL ---
    exp P *ᵥ z ∈ (S.endFloat Z).toSet := by -- --- PROOF ---
  obtain ⟨E, hE, F, hF, hEF⟩ := h.exp_mem
  unfold LinParamSys.StepSeries.endFloat
  set mid := (Interval.point S.rest.centerMat).materialiseMat.inf
  -- the exponential, the middle of the interval part moved to the other
  have hsplit : exp P *ᵥ z = (E + toRealMat mid) *ᵥ z + (F + toRealMat (-mid)) *ᵥ z := by
    have hneg : toRealMat (-mid) = -toRealMat mid := by
      funext i j; exact toReal_neg _
    have hEF' : E + F = exp P := hEF
    rw [← Matrix.add_mulVec, hneg, ← hEF']
    congr 1
    abel
  rw [hsplit]
  refine Plus.plus_outer (S := Zonotope (Vec 𝕋 n)) _ _ (Set.add_mem_add ?_ ?_)
  · rw [Zonotope.materialise_eq, Zonotope.materialiseMat_eq]
    refine LinParamSys.mem_matZonoTimesFloat _ _ (Zonotope.matPlus_outer _ _
      (Set.add_mem_add hE (Zonotope.mem_pointMat mid))) hz
  · rw [Interval.materialiseMat_eq]
    exact Mtimes.mtimes_outer (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) _ Z
      (Set.mem_biUnion (Interval.matPlus_outer _ _ hF (Interval.mem_point (α := Mat 𝕋 n n) (-mid)))
        (Set.mem_image_of_mem _ hz))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
