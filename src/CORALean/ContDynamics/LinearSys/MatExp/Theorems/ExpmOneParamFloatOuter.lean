module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpmOneParamFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.TaylorCoeffBoundsFloat
public import CORALean.ContDynamics.LinearSys.Theorems.ExponentialRemainderFloatOuter
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeMatIntervalContains
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPowOuter
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.OfEntryBoundsMatOuter
public import CORALean.ContSet.Zonotope.Real.Theorems.OfOneParamPolyContains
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
    (MatExp.step_powers C G η).length = η + 1 ∧ ∀ i ≤ η,
      ((MatExp.step_powers C G η).getD i []).length = i + 1 ∧
      ∀ l, aux_coefficient C₀ G₀ i l ∈ (((MatExp.step_powers C G η).getD i []).getD l
        (Interval.point fun _ _ => zero)).toSet := by -- --- PROOF ---
  induction η with
  | zero =>
    refine ⟨rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    refine ⟨rfl, fun l => ?_⟩
    rcases l with _ | l
    · exact Interval.matPow_outer C hC 0
    · simpa [MatExp.step_powers, aux_coefficient] using aux_zero_mem (𝕋 := 𝕋) (n := n)
  | succ η ih =>
    obtain ⟨hlen, h⟩ := ih
    refine ⟨by simp [MatExp.step_powers, hlen], fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (η + 1) with hi' | hi'
    · -- an earlier power, already in the list
      have e : (MatExp.step_powers C G (η + 1)).getD i []
          = (MatExp.step_powers C G η).getD i [] := by
        simp only [MatExp.step_powers]
        rw [List.getD_append _ _ _ _ (by omega)]
      rw [e]
      exact h i (by omega)
    · obtain rfl : i = η + 1 := by omega
      have e : (MatExp.step_powers C G (η + 1)).getD (η + 1) []
          = MatExp.step_nextPower C G ((MatExp.step_powers C G η).getD η []) := by
        simp only [MatExp.step_powers]
        rw [List.getD_append_right _ _ _ _ (by omega)]
        rw [hlen, Nat.sub_self]
        rfl
      obtain ⟨hl, hm⟩ := h η le_rfl
      rw [e]
      exact ⟨by rw [MatExp.step_nextPower, List.length_map, List.length_range, hl],
        aux_nextPower_mem hC hG hl hm⟩

/-- A sum of matrices, each in its interval matrix, is in `Interval.sumTermsMat`. -/
private theorem aux_sumTermsMat_mem {f : ℕ → Interval (Mat 𝕋 n n)} {F : ℕ → Mat ℝ n n} {N : ℕ}
    (h : ∀ k < N, F k ∈ (f k).toSet) : -- --- CONCL ---
    ∑ k ∈ Finset.range N, F k ∈ (Interval.sumTermsMat f N).toSet := by -- --- PROOF ---
  induction N with
  | zero => simpa [Interval.sumTermsMat] using aux_zero_mem (𝕋 := 𝕋) (n := n)
  | succ N ih =>
    rw [Finset.sum_range_succ, Interval.sumTermsMat, Interval.materialiseMat_eq]
    exact Interval.matPlus_outer _ _ (ih fun k hk => h k (by omega)) (h N (by omega))

/-- The coefficient of `βˡ` in the Taylor sum. -/
private noncomputable def aux_series (C G : Mat ℝ n n) (r : ℝ) (η l : ℕ) : Mat ℝ n n :=
  ∑ k ∈ Finset.range (η + 1 - l), (r ^ (l + k) / ((l + k).factorial : ℝ)) •
    aux_coefficient C G (l + k) l

/-- The Taylor sum, collected by the powers of `β`. -/
private theorem aux_expTaylor_eq (C G : Mat ℝ n n) (r β : ℝ) (η : ℕ) : -- --- CONCL ---
    Real.MatExp.expTaylor (r • (C + β • G)) η
      = ∑ l ∈ Finset.range (η + 1), β ^ l • aux_series C G r η l := by -- --- PROOF ---
  have h : ∀ l ∈ Finset.range (η + 1), β ^ l • aux_series C G r η l
      = ∑ i ∈ Finset.range (η + 1),
        β ^ l • (r ^ i / (i.factorial : ℝ)) • aux_coefficient C G i l := by
    intro l hl
    have hl' : l ≤ η + 1 := by have := Finset.mem_range.mp hl; omega
    -- the orders below `l` have no `βˡ`
    rw [← Finset.sum_range_add_sum_Ico _ hl', Finset.sum_Ico_eq_sum_range,
      Finset.sum_eq_zero fun i hi => by
        rw [aux_coefficient_eq_zero C G (Finset.mem_range.mp hi), smul_zero, smul_zero], zero_add,
      aux_series, Finset.smul_sum]
  rw [Finset.sum_congr rfl h, Finset.sum_comm, Real.MatExp.expTaylor]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [smul_pow, aux_pow_eq C G β (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), smul_smul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_comm (β ^ l), inv_mul_eq_div]

/-- A polynomial in `β` with a rest, its coefficients in the interval matrices `v`. -/
private theorem aux_oneParamZonotope_mem {v : ℕ → Interval (Mat 𝕋 n n)} {V : ℕ → Mat ℝ n n} {η : ℕ}
    (hv : ∀ l ≤ η, V l ∈ (v l).toSet) {E : Interval (Mat 𝕋 n n)} {e : Mat ℝ n n} (he : e ∈ E.toSet)
    {β : ℝ} (hβ : |β| ≤ 1) : -- --- CONCL ---
    ∑ l ∈ Finset.range (η + 1), β ^ l • V l + e
      ∈ (MatExp.step_oneParamZonotope v η E).toSet := by -- --- PROOF ---
  have hhalf : ∀ l ≤ η, (1 / 2 : ℝ) • V l
      ∈ (Interval.smul (half FloatOps.one) (half FloatOps.one) (v l)).toSet := fun l hl =>
    Interval.smul_outer (by rw [toReal_half, toReal_one]) (by rw [toReal_half, toReal_one]) _
      (hv l hl)
  refine Zonotope.ofEntryBoundsMat_outer (Real.Zonotope.ofOneParamPoly V η) E ?_ ?_
    (Set.add_mem_add (Real.Zonotope.ofOneParamPoly_contains V η hβ) he)
  · -- the center
    have h := aux_sumTermsMat_mem (N := η / 2) (f := fun l =>
      Interval.smul (half FloatOps.one) (half FloatOps.one) (v (2 * (l + 1))))
      (F := fun l => (1 / 2 : ℝ) • V (2 * (l + 1))) fun l hl => hhalf _ (by omega)
    have e : ∑ l ∈ Finset.Icc 1 (η / 2), (1 / 2 : ℝ) • V (2 * l)
        = ∑ l ∈ Finset.range (η / 2), (1 / 2 : ℝ) • V (2 * (l + 1)) := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun l => (1 / 2 : ℝ) • V (2 * l)) 0 (η / 2) 1]
      rfl
    exact Real.Interval.mem_mat_iff.mp
      (Interval.matPlus_outer _ _ (hv 0 (by omega)) (e ▸ h))
  · -- the generators
    intro k
    by_cases hk : Odd (k.val + 1)
    · simp only [Real.Zonotope.ofOneParamPoly, if_pos hk]
      exact Real.Interval.mem_mat_iff.mp (hv (k.val + 1) k.isLt)
    · simp only [Real.Zonotope.ofOneParamPoly, if_neg hk]
      exact Real.Interval.mem_mat_iff.mp (hhalf (k.val + 1) k.isLt)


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
  obtain ⟨a, ⟨β, hβ, ha⟩, e, he, rfl⟩ := hA
  set j : Fin M.h := ⟨0, by omega⟩ with hj
  have hC : toRealMat M.c + e ∈ (Interval.matPlus (Interval.point M.c) M.I_error).toSet :=
    Interval.matPlus_outer _ _ (Real.Interval.mem_mat_iff.mpr fun _ _ => ⟨le_rfl, le_rfl⟩) he
  have hG : toRealMat (M.G j) ∈ (Interval.point (M.G j)).toSet :=
    Real.Interval.mem_mat_iff.mpr fun _ _ => ⟨le_rfl, le_rfl⟩
  -- the one generator's term is the whole sum
  have hsum : a = toRealMat M.c + β j • toRealMat (M.G j) := by
    rw [ha]
    congr 1
    exact Fintype.sum_eq_single j fun k hk =>
      absurd (Fin.ext (by have h : k.val < M.h := k.isLt; simp only [hj]; omega)) hk
  have hA : (fun x y : Mat ℝ n n => x + y) a e = (toRealMat M.c + e) + β j • toRealMat (M.G j) := by
    show a + e = _
    rw [hsum]; abel
  have hP := (aux_powers_mem (C := (Interval.matPlus (Interval.point M.c) M.I_error).materialiseMat)
    (by rw [Interval.materialiseMat_eq]; exact hC) hG η).2
  have hV : ∀ l ≤ η, aux_series (toRealMat M.c + e) (toRealMat (M.G j)) (toReal r) η l
      ∈ (MatExp.step_seriesCoefficient r η (MatExp.step_powers
        (Interval.matPlus (Interval.point M.c) M.I_error).materialiseMat
        (Interval.point (M.G j)) η) l).toSet := fun l hl =>
    aux_sumTermsMat_mem fun k hk => Interval.smul_outer (MatExp.taylorCoeffBounds_mem hr _).1
      (MatExp.taylorCoeffBounds_mem hr _).2 _ ((hP (l + k) (by omega)).2 l)
  -- the same, read from the list
  have hv : ∀ l ≤ η, aux_series (toRealMat M.c + e) (toRealMat (M.G j)) (toReal r) η l
      ∈ (((List.range (η + 1)).map (MatExp.step_seriesCoefficient r η (MatExp.step_powers
        (Interval.matPlus (Interval.point M.c) M.I_error).materialiseMat
        (Interval.point (M.G j)) η))).getD l (Interval.point fun _ _ => FloatOps.zero)).toSet := by
    intro l hl
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    exact hV l hl
  have hmem := aux_oneParamZonotope_mem hv hrem (hβ j)
  rw [← aux_expTaylor_eq, hA, add_sub_cancel] at hmem
  rw [hA]
  exact hmem

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
