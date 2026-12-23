module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpmOneParamFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.OneParamPowersFloatMem
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.TaylorCoeffBoundsFloat
public import CORALean.ContDynamics.LinearSys.Theorems.ExponentialRemainderFloatOuter
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeMatIntervalContains
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.SumTermsMatOuter
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.ExistsMemOneParam
public import CORALean.ContSet.Zonotope.Float.Theorems.OfOneParamPolyOuter
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# The exponential of every member lies in the float `MatExp.expmOneParam`

[1, Thm. 1] in floats. With `A = C + β G`, `C` the center plus a point of the error box, the powers
are `Aⁱ = ∑ₗ βˡ Wᵢₗ` with `Wᵢ₊₁,ₗ = Wᵢ,ₗ₋₁ G + Wᵢₗ C`, whose interval matrices the powers' lists
hold. Collected by `βˡ`, the Taylor sum is a polynomial in `β`, which `Zonotope.ofOneParamPoly`
encloses; `exponentialRemainder_outer` bounds what the sum leaves out.

## Inputs
* `M` – matrix zonotope of the system
* `r` – step length
* `η` – Taylor order
* `A` – member of the matrix zonotope

## Hypotheses
* `hr` – step not negative
* `hA` – `A` lies in the matrix zonotope

## Conclusion
* `e^{r A}` lies in the matrix zonotope returned

## References

* [1] [M. Althoff and J. M. Dolan. "Reachability Computation of Low-Order Models for the Safety
      Verification of High-Order Road Vehicle Models". 2012 American Control Conference (ACC),
      2012.](../../../../../../references/2012/althoff-acc-low-order-models.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix NormedSpace Pointwise FloatOps SoundFloatArithmetic

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The Taylor sum of a power series in `r`, collected by the powers of `β`. -/
private theorem aux_expTaylor_eq {M : Mat ℝ n n} {K : ℕ → ℕ → Mat ℝ n n} (r β : ℝ) (η : ℕ)
    (h0 : ∀ i l, i < l → K i l = 0)
    (hM : ∀ i N, i ≤ N → M ^ i = ∑ l ∈ Finset.range (N + 1), β ^ l • K i l) : -- --- CONCL ---
    Real.MatExp.expTaylor (r • M) η
      = ∑ l ∈ Finset.range (η + 1), β ^ l • ∑ k ∈ Finset.range (η + 1 - l),
        (r ^ (l + k) / ((l + k).factorial : ℝ)) • K (l + k) l := by -- --- PROOF ---
  have h : ∀ l ∈ Finset.range (η + 1), (β ^ l • ∑ k ∈ Finset.range (η + 1 - l),
        (r ^ (l + k) / ((l + k).factorial : ℝ)) • K (l + k) l)
      = ∑ i ∈ Finset.range (η + 1), β ^ l • (r ^ i / (i.factorial : ℝ)) • K i l := by
    intro l hl
    have hl' : l ≤ η + 1 := by have := Finset.mem_range.mp hl; omega
    -- the orders below `l` have no `βˡ`
    rw [← Finset.sum_range_add_sum_Ico _ hl', Finset.sum_Ico_eq_sum_range,
      Finset.sum_eq_zero (s := Finset.range l) fun i hi => by
        rw [h0 i l (Finset.mem_range.mp hi), smul_zero, smul_zero], zero_add, Finset.smul_sum]
  rw [Finset.sum_congr rfl h, Finset.sum_comm, Real.MatExp.expTaylor]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [smul_pow, hM i η (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_comm (β ^ l), inv_mul_eq_div]


-- =======================================  MAIN THEOREM  ======================================= --

/-- `e^{r A}` lies in the enclosure for every member `A` of the matrix zonotope. -/
theorem MatExp.exp_mem_expmOneParam (M : Zonotope (Mat 𝕋 n n)) {r : 𝕋} (hr : 0 ≤ toReal r) (η : ℕ)
    {A : Mat ℝ n n} (hA : A ∈ M.toSet) : -- --- CONCL ---
    ∀ X ∈ MatExp.expmOneParam M r η, exp (toReal r • A) ∈ X.toSet := by -- --- PROOF ---
  intro X hX
  rw [MatExp.expmOneParam] at hX
  split at hX
  case isFalse => simp at hX
  rename_i h1
  simp only [Option.bind_eq_bind, Option.mem_def, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hX
  obtain ⟨E, hE, rfl⟩ := hX
  rw [Zonotope.materialiseMat_eq]
  -- the remainder at `r A`
  have hrem := MatExp.exponentialRemainder_outer _ η E hE (toReal r • A)
    (by
      rw [Interval.materialiseMat_eq]
      exact Interval.smul_outer le_rfl le_rfl _ (Zonotope.matInterval_contains M hA))
  -- `A = C + β G`, `C` the center and a point of the error box
  obtain ⟨C₀, β, hC, hG, hβ, hA⟩ := Zonotope.exists_mem_oneParam M h1 hA
  obtain ⟨K, h0, hpow, hK⟩ := MatExp.exists_coefficient_mem_oneParamPowers β
    (C := (Interval.matPlus (Interval.point M.c) M.I_error).materialiseMat)
    (by rw [Interval.materialiseMat_eq]; exact hC) hG
  -- the coefficients of the series, read from the list
  have hv : ∀ l ≤ η, (∑ k ∈ Finset.range (η + 1 - l),
        (toReal r ^ (l + k) / ((l + k).factorial : ℝ)) • K (l + k) l)
      ∈ (((List.range (η + 1)).map (MatExp.step_seriesCoefficient r η (MatExp.oneParamPowers
        (Interval.matPlus (Interval.point M.c) M.I_error).materialiseMat
        (Interval.point (M.G ⟨0, by omega⟩)) η))).getD l
        (Interval.point fun _ _ => FloatOps.zero)).toSet := by
    intro l hl
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    exact Interval.sumTermsMat_outer fun k hk => Interval.smul_outer
      (MatExp.taylorCoeffBounds_mem hr _).1 (MatExp.taylorCoeffBounds_mem hr _).2 _
      (hK η (l + k) (by omega) l)
  have hmem := Zonotope.ofOneParamPoly_outer hv hrem hβ
  rw [← aux_expTaylor_eq _ _ _ h0 hpow, hA, add_sub_cancel] at hmem
  exact hmem

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
