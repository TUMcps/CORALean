module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpTaylor
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpMatZonoPartialSumFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.InvFactorialBoundsFloat
public import CORALean.ContSet.Zonotope.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MatSmulOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MpowerOuter

@[expose] public section

/-!
# The partial sum of the set holds the partial sum of every matrix

Term by term: the power (`mpower_outer`), its scaling (`matSmul_outer`) and the sum
(`matPlus_outer`).

## Inputs
* `M` – matrix zonotope
* `A` – matrix
* `k` – order

## Hypotheses
* `hA` – `A` lies in `M`

## Conclusion
* the series of `A` up to order `k` lies in the partial sum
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

theorem MatExp.mem_expMatZonoPartialSum (M : Zonotope (Mat 𝕋 n n)) {A : Mat ℝ n n}
    (hA : A ∈ M.toSet) (k : ℕ) : -- --- CONCL ---
    Real.MatExp.expTaylor A k ∈ (MatExp.expMatZonoPartialSum M k).toSet := by -- --- PROOF ---
  induction k with
  | zero =>
    have h : Real.MatExp.expTaylor A 0 = A ^ 0 := by simp [Real.MatExp.expTaylor]
    rw [h]
    exact Zonotope.mpower_outer M hA 0
  | succ k ih =>
    -- the next term is the next power, scaled
    have h : Real.MatExp.expTaylor A (k + 1)
        = Real.MatExp.expTaylor A k + ((Nat.factorial (k + 1) : ℝ)⁻¹) • A ^ (k + 1) := by
      rw [Real.MatExp.expTaylor, Finset.sum_range_succ]
      rfl
    rw [h]
    have hf := MatExp.invFactorialBounds_mem (𝕋 := 𝕋) (k + 1)
    exact Zonotope.matPlus_outer _ _ (Set.add_mem_add ih
      (Zonotope.matSmul_outer hf.1 hf.2 _ (Zonotope.mpower_outer M hA (k + 1))))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
