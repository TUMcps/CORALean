module

public import CORALean.ContDynamics.LinParamSys.Operations.OverFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.ExpDiffMemTieFloat
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Theorems.EncloseCutOuter

@[expose] public section

/-!
# The states of a step without an input lie in `overFloat`

`e^{θ P} z = (1 - θ) z + θ y + (e^{θ P} - 1 - θ (e^P - 1)) z + θ (e^P z - y)` for any end `y`, so
the segments may lead to ends that a constant input moved.

## Inputs
* `S` – series
* `P` – matrix of the step
* `Z` – start set
* `Zend` – set of the ends
* `z` – start of the step
* `y` – end of the step
* `θ` – fraction of the step

## Hypotheses
* `h` – the series encloses the exponential of `P`
* `hz` – start in its set
* `hy` – end in its set
* `h0` – fraction not negative
* `h1` – fraction at most one

## Conclusion
* `e^{θ P} z + θ (y - e^P z)` lies in the computed set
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

theorem LinParamSys.StepSeries.Encloses.overFloat_outer {S : LinParamSys.StepSeries 𝕋 n}
    {P : Mat ℝ n n} (h : S.Encloses P) {Z Zend : Zonotope (Vec 𝕋 n)} {z y : Vec ℝ n}
    (hz : z ∈ Z.toSet) (hy : y ∈ Zend.toSet) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : -- --- CONCL ---
    exp (θ • P) *ᵥ z + θ • (y - exp P *ᵥ z) ∈ (S.overFloat Z Zend).toSet := by -- --- PROOF ---
  have hsplit : exp (θ • P) *ᵥ z + θ • (y - exp P *ᵥ z) = ((1 - θ) • z + θ • y)
      + (exp (θ • P) - 1 - θ • (exp P - 1)) *ᵥ z := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul, smul_sub,
      one_smul]
    abel
  rw [hsplit]
  refine Plus.plus_outer (Z.encloseCut Zend) _
    (Set.add_mem_add (Zonotope.encloseCut_outer _ _ ?_) ?_)
  · exact ⟨z, hz, y, hy, 1 - θ, ⟨by linarith, by linarith⟩, by rw [sub_sub_cancel]⟩
  · exact Mtimes.mtimes_outer (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) _ Z
      (Set.mem_biUnion (h.expDiff_mem_tieFloat h0 h1) (Set.mem_image_of_mem _ hz))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
