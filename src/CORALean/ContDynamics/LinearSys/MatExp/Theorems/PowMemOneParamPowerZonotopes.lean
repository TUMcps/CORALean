module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.OneParamPowerZonotopesFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.OneParamPowersFloatMem
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.PowDownFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.PowUpFloat
public import CORALean.ContSet.Zonotope.Float.Theorems.ExistsMemOneParam
public import CORALean.ContSet.Zonotope.Float.Theorems.MatSmulOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.OfEntryBoundsMatOuter

@[expose] public section

/-!
# The powers of a member lie in the powers of a one-parameter matrix zonotope

## Inputs
* `M` – matrix zonotope
* `r` – step
* `η` – number of powers
* `k` – index of a power
* `A` – matrix

## Hypotheses
* `h` – one generator
* `hr` – step not negative
* `hk` – index within the list
* `hA` – matrix in the matrix zonotope

## Conclusion
* `(r A)^{k+1}` lies in the `k`-th zonotope
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic Matrix Pointwise

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.pow_mem_oneParamPowerZonotopes (M : Zonotope (Mat 𝕋 n n)) (h : M.h = 1) {r : 𝕋}
    (hr : 0 ≤ toReal r) {η k : ℕ} (hk : k < (MatExp.oneParamPowerZonotopes M r η).length)
    {A : Mat ℝ n n} (hA : A ∈ M.toSet) : -- --- CONCL ---
    (toReal r • A) ^ (k + 1)
      ∈ (MatExp.oneParamPowerZonotopes M r η)[k].toSet := by -- --- PROOF ---
  obtain ⟨C₀, β, hC, hG, hβ, rfl⟩ := Zonotope.exists_mem_oneParam M h hA
  obtain ⟨K, -, hpow, hK⟩ := MatExp.exists_coefficient_mem_oneParamPowers β
    (C := (Interval.matPlus (Interval.point M.c) M.I_error).materialiseMat)
    (by rw [Interval.materialiseMat_eq]; exact hC) hG
  have hk' : k < η := by
    simpa [MatExp.oneParamPowerZonotopes, h] using hk
  simp only [MatExp.oneParamPowerZonotopes, dif_pos h, List.getElem_ofFn]
  rw [smul_pow]
  refine Zonotope.matSmul_outer (MatExp.powDown_le hr _) (MatExp.le_powUp hr _) _ ?_
  -- the polynomial: the constant coefficient as center, `β^(j+1)` on the others
  set E : Interval (Mat 𝕋 n n) := Interval.point fun _ _ => zero with hE
  have h0 : (0 : Mat ℝ n n) ∈ E.toSet := Real.Interval.mem_mat_iff.mpr fun _ _ => by
    show toReal FloatOps.zero ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ toReal FloatOps.zero
    simp [toReal_zero]
  have hb : ∀ l i j, toReal ((((MatExp.oneParamPowers
          (Interval.matPlus (Interval.point M.c) M.I_error).materialiseMat
          (Interval.point (M.G ⟨0, by omega⟩)) η).getD (k + 1) []).getD l E).inf i j)
        ≤ K (k + 1) l i j
      ∧ K (k + 1) l i j ≤ toReal ((((MatExp.oneParamPowers
          (Interval.matPlus (Interval.point M.c) M.I_error).materialiseMat
          (Interval.point (M.G ⟨0, by omega⟩)) η).getD (k + 1) []).getD l E).sup i j) :=
    fun l i j => Real.Interval.mem_mat_iff.mp (hK η (k + 1) hk' l) i j
  have hsub := Zonotope.ofEntryBoundsMat_outer
    (⟨k + 1, K (k + 1) 0, fun j => K (k + 1) (j.val + 1)⟩ : Real.Zonotope (Mat ℝ n n))
    E (hb 0) (fun j => hb (j.val + 1))
  refine hsub ?_
  rw [hpow (k + 1) (k + 1) le_rfl, ← add_zero (∑ l ∈ Finset.range (k + 1 + 1), _)]
  -- the coefficients as generators, the powers of `β` as factors
  refine Set.add_mem_add ⟨fun j => β ^ (j.val + 1), fun j => ?_, ?_⟩ h0
  · rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hβ
  · rw [Finset.sum_range_succ', pow_zero, one_smul, add_comm,
      Fin.sum_univ_eq_sum_range (fun j => β ^ (j + 1) • K (k + 1) (j + 1))]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
