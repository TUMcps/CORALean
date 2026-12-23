module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.OneParamPowerBoxesFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.OneParamPowersFloatMem
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeMatIntervalContains
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.ExistsMemOneParam
public import CORALean.ContSet.Zonotope.Float.Theorems.OfOneParamPolyOuter

@[expose] public section

/-!
# The powers of every member lie in `MatExp.oneParamPowerBoxes`

A member is `C₀ + β G` with `C₀` the center and a point of the error box
(`Zonotope.exists_mem_oneParam`). Its power is a polynomial in `β` with coefficients in the lists of
`MatExp.oneParamPowers` [1, Thm. 1], which `Zonotope.ofOneParamPoly_outer` puts in the matrix
zonotope that is boxed.

## Inputs
* `M` – matrix zonotope
* `η` – highest power
* `i` – power
* `A` – member of the matrix zonotope

## Hypotheses
* `h` – one generator
* `hi` – power at most `η`
* `hA` – `A` lies in the matrix zonotope

## Conclusion
* the power of the member lies in its box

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

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.pow_mem_oneParamPowerBoxes (M : Zonotope (Mat 𝕋 n n)) (h : M.h = 1) {η i : ℕ}
    (hi : i ≤ η) {A : Mat ℝ n n} (hA : A ∈ M.toSet) : -- --- CONCL ---
    A ^ i ∈ ((MatExp.oneParamPowerBoxes M η).getD i
      (Interval.point fun _ _ => zero)).toSet := by -- --- PROOF ---
  obtain ⟨C₀, β, hC, hG, hβ, rfl⟩ := Zonotope.exists_mem_oneParam M h hA
  obtain ⟨K, -, hpow, hK⟩ := MatExp.exists_coefficient_mem_oneParamPowers β
    (C := (Interval.matPlus (Interval.point M.c) M.I_error).materialiseMat)
    (by rw [Interval.materialiseMat_eq]; exact hC) hG
  rw [MatExp.oneParamPowerBoxes, dif_pos h, List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_map, List.getElem_range, Interval.materialiseMat_eq]
  refine Zonotope.matInterval_contains _ ?_
  -- the polynomial, with nothing left over
  have h0 : (0 : Mat ℝ n n) ∈ (Interval.point fun _ _ => (zero : 𝕋) :
      Interval (Mat 𝕋 n n)).toSet := Real.Interval.mem_mat_iff.mpr fun _ _ => by
    show toReal FloatOps.zero ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ toReal FloatOps.zero
    simp [toReal_zero]
  have hm := Zonotope.ofOneParamPoly_outer (V := K i) (η := i) (fun l _ => hK η i hi l) h0 hβ
  rwa [add_zero, ← hpow i i le_rfl] at hm

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
