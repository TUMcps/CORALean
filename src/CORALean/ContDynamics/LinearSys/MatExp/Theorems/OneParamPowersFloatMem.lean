module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.OneParamPowersFloat
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPowOuter
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# The lists of `MatExp.oneParamPowers` hold the coefficients of every power

`(C + β G)ⁱ = ∑ₗ βˡ Fᵢₗ` with `Fᵢ₊₁,ₗ = Fᵢ,ₗ₋₁ G + Fᵢₗ C` [1, Thm. 1]: times `C` keeps the power of
the parameter, times `β G` raises it. The interval matrices of the lists follow the same
recurrence, so they hold these coefficients, whatever the parameter is.

## Inputs
* `C` – interval matrix of the center
* `G` – interval matrix of the generator
* `C₀` – member of the center's interval matrix
* `G₀` – member of the generator's interval matrix
* `β` – value of the uncertain parameter

## Hypotheses
* `hC` – the center's member lies in its interval matrix
* `hG` – the generator's member lies in its interval matrix

## Conclusion
* coefficients of all powers of `C₀ + β G₀` lie in the interval matrices of the lists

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


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The coefficient of `βˡ` in `(C + β G)ⁱ`. -/
private def aux_coefficient (C G : Mat ℝ n n) : ℕ → ℕ → Mat ℝ n n
  | 0, l => if l = 0 then 1 else 0
  | i + 1, l =>
    (if l = 0 then 0 else aux_coefficient C G i (l - 1) * G) + aux_coefficient C G i l * C

private theorem aux_coefficient_eq_zero (C G : Mat ℝ n n) {i l : ℕ} (h : i < l) :
    aux_coefficient C G i l = 0 := by
  induction i generalizing l with
  | zero => exact if_neg (by omega)
  | succ i ih => simp [aux_coefficient, ih (by omega : i < l - 1), ih (by omega : i < l)]

/-- The power by its coefficients, in any range that holds them. -/
private theorem aux_pow_eq (C G : Mat ℝ n n) (β : ℝ) {i N : ℕ} (h : i ≤ N) : -- --- CONCL ---
    (C + β • G) ^ i
      = ∑ l ∈ Finset.range (N + 1), β ^ l • aux_coefficient C G i l := by -- --- PROOF ---
  induction i with
  | zero =>
    rw [Finset.sum_range_succ']
    simp [aux_coefficient]
  | succ i ih =>
    -- times `C` keeps the power of `β`, times `β G` raises it
    have hC : (C + β • G) ^ i * C
        = ∑ l ∈ Finset.range (N + 1), β ^ l • (aux_coefficient C G i l * C) := by
      rw [ih (by omega), Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by rw [smul_mul_assoc]
    have hG : (C + β • G) ^ i * (β • G)
        = ∑ l ∈ Finset.range N, β ^ (l + 1) • (aux_coefficient C G i l * G) := by
      rw [ih (by omega), Finset.sum_range_succ, aux_coefficient_eq_zero C G (by omega : i < N),
        smul_zero, add_zero, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ]
    -- the sum over `βˡ⁺¹`, read at the powers above zero
    have hS : ∑ l ∈ Finset.range (N + 1),
          β ^ l • (if l = 0 then 0 else aux_coefficient C G i (l - 1) * G)
        = ∑ l ∈ Finset.range N, β ^ (l + 1) • (aux_coefficient C G i l * G) := by
      rw [Finset.sum_range_succ']
      simp
    rw [pow_succ, mul_add, hC, hG, ← hS, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [aux_coefficient, smul_add, add_comm]

private theorem aux_zero_mem :
    (0 : Mat ℝ n n) ∈ (Interval.point fun _ _ => (zero : 𝕋) : Interval (Mat 𝕋 n n)).toSet :=
  Real.Interval.mem_mat_iff.mpr fun i j => by
    show toReal FloatOps.zero ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ toReal FloatOps.zero
    simp [toReal_zero]

/-- The next power's list holds the next coefficients. -/
private theorem aux_nextPower_mem {C G : Interval (Mat 𝕋 n n)} {C₀ G₀ : Mat ℝ n n}
    (hC : C₀ ∈ C.toSet) (hG : G₀ ∈ G.toSet) {P : List (Interval (Mat 𝕋 n n))} {i : ℕ}
    (hlen : P.length = i + 1)
    (hP : ∀ l, aux_coefficient C₀ G₀ i l
      ∈ (P.getD l (Interval.point fun _ _ => zero)).toSet) (l : ℕ) : -- --- CONCL ---
    aux_coefficient C₀ G₀ (i + 1) l
      ∈ ((MatExp.step_nextPower C G P).getD l
        (Interval.point fun _ _ => zero)).toSet := by -- --- PROOF ---
  by_cases hl : l < P.length + 1
  · rw [MatExp.step_nextPower, List.getD_eq_getElem _ _ (by simpa using hl)]
    simp only [List.getElem_map, List.getElem_range, Interval.materialiseMat_eq]
    have h := Interval.matMul_outer _ _ (hP l) hC
    by_cases h0 : l = 0
    · simpa [aux_coefficient, h0] using h0 ▸ h
    · rw [if_neg h0, aux_coefficient, if_neg h0]
      exact Interval.matPlus_outer _ _ (Interval.matMul_outer _ _ (hP (l - 1)) hG) h
  · rw [List.getD_eq_default _ _ (by simpa [MatExp.step_nextPower] using hl),
      aux_coefficient_eq_zero _ _ (by omega)]
    exact aux_zero_mem

/-- The lists hold the coefficients of every power. -/
private theorem aux_powers_mem {C G : Interval (Mat 𝕋 n n)} {C₀ G₀ : Mat ℝ n n}
    (hC : C₀ ∈ C.toSet) (hG : G₀ ∈ G.toSet) (η : ℕ) : -- --- CONCL ---
    (MatExp.oneParamPowers C G η).length = η + 1 ∧ ∀ i ≤ η,
      ((MatExp.oneParamPowers C G η).getD i []).length = i + 1 ∧
      ∀ l, aux_coefficient C₀ G₀ i l ∈ (((MatExp.oneParamPowers C G η).getD i []).getD l
        (Interval.point fun _ _ => zero)).toSet := by -- --- PROOF ---
  induction η with
  | zero =>
    refine ⟨rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    refine ⟨rfl, fun l => ?_⟩
    rcases l with _ | l
    · exact Interval.matPow_outer C hC 0
    · simpa [MatExp.oneParamPowers, aux_coefficient] using aux_zero_mem (𝕋 := 𝕋) (n := n)
  | succ η ih =>
    obtain ⟨hlen, h⟩ := ih
    refine ⟨by simp [MatExp.oneParamPowers, hlen], fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (η + 1) with hi' | hi'
    · -- an earlier power, already in the list
      have e : (MatExp.oneParamPowers C G (η + 1)).getD i []
          = (MatExp.oneParamPowers C G η).getD i [] := by
        simp only [MatExp.oneParamPowers]
        rw [List.getD_append _ _ _ _ (by omega)]
      rw [e]
      exact h i (by omega)
    · obtain rfl : i = η + 1 := by omega
      have e : (MatExp.oneParamPowers C G (η + 1)).getD (η + 1) []
          = MatExp.step_nextPower C G ((MatExp.oneParamPowers C G η).getD η []) := by
        simp only [MatExp.oneParamPowers]
        rw [List.getD_append_right _ _ _ _ (by omega)]
        rw [hlen, Nat.sub_self]
        rfl
      obtain ⟨hl, hm⟩ := h η le_rfl
      rw [e]
      exact ⟨by rw [MatExp.step_nextPower, List.length_map, List.length_range, hl],
        aux_nextPower_mem hC hG hl hm⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.exists_coefficient_mem_oneParamPowers {C G : Interval (Mat 𝕋 n n)}
    {C₀ G₀ : Mat ℝ n n} (β : ℝ) (hC : C₀ ∈ C.toSet) (hG : G₀ ∈ G.toSet) :
    ∃ K : ℕ → ℕ → Mat ℝ n n, (∀ i l, i < l → K i l = 0) ∧
      (∀ i N, i ≤ N → (C₀ + β • G₀) ^ i = ∑ l ∈ Finset.range (N + 1), β ^ l • K i l) ∧
      ∀ η, ∀ i ≤ η, ∀ l, K i l ∈ (((MatExp.oneParamPowers C G η).getD i []).getD l
        (Interval.point fun _ _ => zero)).toSet :=
  ⟨aux_coefficient C₀ G₀, fun _ _ h => aux_coefficient_eq_zero C₀ G₀ h,
    fun _ _ h => aux_pow_eq C₀ G₀ β h, fun η i hi => ((aux_powers_mem hC hG η).2 i hi).2⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
