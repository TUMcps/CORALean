module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpMatZonoSumFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpMatZonoPartialSumFloatMem
public import CORALean.ContDynamics.LinearSys.Theorems.ExponentialRemainderFloatOuter
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeMatIntervalContains
public import CORALean.ContSet.Zonotope.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.OfIntervalMatOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.TransposeExact

@[expose] public section

/-!
# CORA.cpp's matrix zonotope exponential encloses the exponential

For every matrix `A` of the set, the partial sum of its series lies in the partial sum of the set
(`mpower_outer`, `matSmul_outer`, `matPlus_outer`), and what is left in the remainder of the
interval matrix (`exponentialRemainder_outer`).

## Inputs
* `M` – matrix zonotope
* `η` – order of the series

## Hypotheses
* none

## Conclusion
* the exponential of every matrix of `M` lies in the result
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open NormedSpace

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.expMatZonoSum_outer (M : Zonotope (Mat 𝕋 n n)) (η : ℕ) : -- --- CONCL ---
    ∀ E ∈ MatExp.expMatZonoSum M η, ∀ A : Mat ℝ n n, A ∈ M.toSet →
      exp A ∈ E.toSet := by -- --- PROOF ---
  intro E hE A hA
  obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp hE
  have hr := MatExp.exponentialRemainder_outer M.matInterval η R hR A
    (Zonotope.matInterval_contains M hA)
  -- the remainder, transposed twice, in the set of its generators
  have hz : exp A - Real.MatExp.expTaylor A η
      ∈ (Zonotope.ofIntervalMat R.transpose).transpose.toSet := by
    rw [Zonotope.transpose_exact]
    refine ⟨(exp A - Real.MatExp.expTaylor A η).transpose,
      Zonotope.ofIntervalMat_outer _ ?_, Matrix.transpose_transpose _⟩
    exact Interval.mem_mat_iff.mpr fun i j => Interval.mem_mat_iff.mp hr j i
  have h := Zonotope.matPlus_outer _ _
    (Set.add_mem_add (MatExp.mem_expMatZonoPartialSum M hA η) hz)
  rwa [add_sub_cancel] at h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
