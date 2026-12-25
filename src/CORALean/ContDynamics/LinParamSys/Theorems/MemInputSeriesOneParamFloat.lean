module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.OneParamPowerZonotopesFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.OneParamPowersFloatMem
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.PowDownFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.PowUpFloat
public import CORALean.ContSet.Zonotope.Float.Theorems.MatSmulOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.OfEntryBoundsMatOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ExistsMemOneParam
public import CORALean.ContDynamics.LinParamSys.Operations.InputSeriesOneParamFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.MemInputSeriesFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.MemTieFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.NormUpperBoundFloat
public import CORALean.ContDynamics.LinearSys.Theorems.ExponentialRemainderFloatSubset
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter
public import CORALean.ContSet.Interval.Real.Theorems.NormLeAbsMax

@[expose] public section

/-!
# The one-parameter series of a constant matrix encloses the run

For a constant `A` in a matrix zonotope with one generator, `LinParamSys.inputSeriesOneParamFloat`
computes the powers, the remainder and the norm bound, and the general theorems apply to them: the
input solution from `0` and, with the mapping `F`, the homogeneous run.

## Inputs
* `B` – input matrix, if any
* `c` – constant offset
* `U` – centered input set
* `uTrans` – constant input
* `M` – matrix zonotope
* `r` – step
* `η` – Taylor order
* `order` – zonotope order
* `A` – matrix
* `u` – input signal
* `x` – run from the origin
* `y` – homogeneous run

## Hypotheses
* `hr` – step positive
* `hη` – Taylor order positive
* `hA` – matrix in the zonotope
* `hu` – input integrable
* `hU0` – origin in the input set
* `huU` – input values in the shifted set
* `hxc` – run continuous
* `hx` – run from the origin
* `hyc` – homogeneous run continuous
* `hy` – homogeneous run

## Conclusion
* the run in the computed sets, the homogeneous run as chord plus correction
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic NormedSpace Matrix ContSet ContSetLike
open MeasureTheory Pointwise

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- `(r A)^{k+1}` lies in the `k`-th zonotope of the powers. -/
private theorem aux_pow_mem (M : Zonotope (Mat 𝕋 n n)) (h : M.h = 1) {r : 𝕋}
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
    (⟨k + 1, K (k + 1) 0, fun j => K (k + 1) (j.val + 1)⟩ : CORALean.Real.Zonotope (Mat ℝ n n))
    E (hb 0) (fun j => hb (j.val + 1))
  refine hsub ?_
  rw [hpow (k + 1) (k + 1) le_rfl, ← add_zero (∑ l ∈ Finset.range (k + 1 + 1), _)]
  -- the coefficients as generators, the powers of `β` as factors
  refine Set.add_mem_add ⟨fun j => β ^ (j.val + 1), fun j => ?_, ?_⟩ h0
  · rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hβ
  · rw [Finset.sum_range_succ', pow_zero, one_smul, add_comm,
      Fin.sum_univ_eq_sum_range (fun j => β ^ (j + 1) • K (k + 1) (j + 1))]


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.mem_inputSeriesOneParamFloat {B : Option (Mat 𝕋 n m)} {c : Vec 𝕋 n}
    {U : Zonotope (Vec 𝕋 m)} {uTrans : Vec 𝕋 m} {M : Zonotope (Mat 𝕋 n n)} {r : 𝕋}
    {η order : ℕ} (hr : 0 < toReal r) (hη : 1 ≤ η) {A : Mat ℝ n n} (hA : A ∈ M.toSet)
    {u : ℝ → Vec ℝ m} (hu : ∀ a b, IntervalIntegrable u volume a b)
    (hU0 : (0 : Vec ℝ m) ∈ U.toSet)
    (huU : ∀ s ∈ Set.Icc 0 (toReal r), u s - (fun j => toReal (uTrans j)) ∈ U.toSet)
    {x : ℝ → Vec ℝ n} (hxc : ContinuousOn x (Set.Icc 0 (toReal r)))
    (hx : ∀ s ∈ Set.Icc 0 (toReal r), x s = ∫ σ in (0:ℝ)..s,
      (A *ᵥ x σ + ((B.elim 0 toRealMat) *ᵥ u σ + fun i => toReal (c i))))
    {y : ℝ → Vec ℝ n} (hyc : ContinuousOn y (Set.Icc 0 (toReal r)))
    (hy : ∀ s ∈ Set.Icc 0 (toReal r), y s = y 0 + ∫ σ in (0:ℝ)..s, A *ᵥ y σ) : -- --- CONCL ---
    ∀ res ∈ LinParamSys.inputSeriesOneParamFloat B c U uTrans M r η order,
      (∀ t ∈ Set.Icc 0 (toReal r), ∃ τ ∈ res.1.trans.toSet, ∃ κ ∈ res.1.correction.toSet,
        ∃ τ' ∈ res.1.trans.toSet, ∃ z ∈ res.1.input.toSet,
          x t = (t / toReal r) • τ + κ + (z - τ')) ∧
      x (toReal r) ∈ res.1.input.toSet ∧
      ∀ t ∈ Set.Icc 0 (toReal r), ∃ N : ℕ → Mat ℝ n n, ∃ F ∈ res.2.toSet,
        y t = y 0 + (t / toReal r) • (∑ k ∈ Finset.range η,
            ((Nat.factorial (k + 1) : ℝ))⁻¹ • (N (k + 1) *ᵥ y 0))
          + F *ᵥ y 0 := by -- --- PROOF ---
  intro res hres
  unfold LinParamSys.inputSeriesOneParamFloat at hres
  split_ifs at hres with h1
  swap
  · cases hres
  simp only [Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hres
  obtain ⟨rem, hrem, res', hres', rfl⟩ := hres
  set P := MatExp.oneParamPowerZonotopes M r η with hP
  have hlen : P.length = η := by
    rw [hP, MatExp.oneParamPowerZonotopes, dif_pos h1, List.length_ofFn]
  -- 1. the powers hold the products of the constant matrix
  have hZ : ∀ (k : ℕ) (hk : k < P.length) (s : List ℝ), s.length = k + 1 →
      (s.map fun _ => toReal r • A).prod ∈ P[k].toSet := fun k hk s hs => by
    rw [List.map_const', List.prod_replicate, hs]
    exact aux_pow_mem M h1 hr.le hk hA
  have hI : ∀ (k : ℕ) (hk : k < ([] : List (Interval (Mat 𝕋 n n))).length) (s : List ℝ),
      s.length = P.length + k + 1 →
      (s.map fun _ => toReal r • A).prod ∈ ([] : List (Interval (Mat 𝕋 n n)))[k].toSet :=
    fun k hk => absurd hk (Nat.not_lt_zero k)
  -- 2. the box of `r A`, its remainder and the norm bound
  set X := (Interval.smul r r M.matInterval).materialiseMat with hX
  have hXmem : toReal r • A ∈ X.toSet := by
    rw [hX, Interval.materialiseMat_eq]
    exact Interval.smul_outer le_rfl le_rfl _ (Zonotope.matInterval_contains _ hA)
  have hXrem : ∃ Y : CORALean.Real.Interval (Mat ℝ n n), (∀ _ : ℝ, toReal r • A ∈ Y.toSet)
      ∧ (CORALean.Real.MatExp.exponentialRemainder Y
          (P.length + ([] : List (Interval (Mat 𝕋 n n))).length)).toSet ⊆ rem.toSet :=
    ⟨X.nominal, fun _ => hXmem, by
      rw [hlen, List.length_nil, Nat.add_zero]
      exact MatExp.exponentialRemainder_subset X η rem hrem⟩
  have hnorm : ‖A‖ ≤ toReal (MatExp.normUpperBound M.matInterval) :=
    (CORALean.Real.Interval.norm_le_absMax (Zonotope.matInterval_contains _ hA)).trans
      (MatExp.norm_absMax_le_normUpperBound _)
  have hAi : ∀ (i j : Fin n) (a b : ℝ), IntervalIntegrable (fun _ : ℝ => A i j) volume a b :=
    fun _ _ _ _ => intervalIntegrable_const
  -- the two general theorems at the constant signal
  have h := LinParamSys.mem_inputSeriesFloat (A := fun _ => A) hr hAi (fun _ => hnorm) hZ hI
    (by rw [hlen]; exact hη.trans (Nat.le_add_right _ _)) hXrem hu hU0 huU hxc hx res' hres'
  refine ⟨h.1, h.2, fun t ht => ?_⟩
  obtain ⟨N, -, -, F, hF, he⟩ :=
    LinParamSys.mem_tieFloat (A := fun _ => A) hr hAi hZ hI hXrem hyc hy t ht
  rw [hlen, List.length_nil, Nat.add_zero] at he
  exact ⟨N, F, hF, he⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
