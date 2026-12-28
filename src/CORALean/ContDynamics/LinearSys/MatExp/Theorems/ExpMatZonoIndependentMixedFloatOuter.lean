module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpMatZonoIndependentMixedFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpIntervalMixedRestFloatMem
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpMatZonoPartialSumFloatMem
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeMatIntervalContains
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MpowerOuter
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public section

/-!
# The split series of a matrix zonotope encloses the exponential

For every matrix of the set, its series up to `k` lies in the matrix zonotope part and the tail in
the interval part.

## Inputs
* `M` – matrix zonotope
* `k` – order of the split
* `η` – order of the series

## Hypotheses
* `hkη` – the split is below the order

## Conclusion
* the exponential of every matrix of `M` lies in the sum of the two parts
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open NormedSpace FloatOps SoundFloatArithmetic
open scoped Pointwise

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.expMatZonoIndependentMixed_outer (M : Zonotope (Mat 𝕋 n n)) {k η : ℕ}
    (hkη : k < η) : -- --- CONCL ---
    ∀ E ∈ MatExp.expMatZonoIndependentMixed M k η, ∀ A : Mat ℝ n n, A ∈ M.toSet →
      exp A ∈ E.1.toSet + E.2.toSet := by -- --- PROOF ---
  intro E hE A hA
  obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp hE
  -- the power past the split, in the product of the boxes
  have hbox := Zonotope.matInterval_contains M hA
  have hnext : A ^ (k + 1)
      ∈ (Interval.matMul M.matInterval (M.mpower k).matInterval).materialiseMat.toSet := by
    rw [Interval.materialiseMat_eq, pow_succ']
    exact Interval.matMul_outer _ _ hbox
      (Zonotope.matInterval_contains _ (Zonotope.mpower_outer M hA k))
  have hrest := MatExp.mem_expIntervalMixedRest M.matInterval _ hkη hbox hnext R hR
  refine ⟨_, MatExp.mem_expMatZonoPartialSum M hA k, _, hrest, ?_⟩
  exact add_sub_cancel _ _

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
