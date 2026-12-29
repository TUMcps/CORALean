module

public import CORALean.ContDynamics.LinParamSys.Definitions.StepSeriesEncloses
public import CORALean.ContDynamics.LinParamSys.Operations.TieFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.ExistsSeriesPowerSets
public import CORALean.ContDynamics.LinParamSys.Theorems.MemSeriesPower
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.CorrCoeffLowTightFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.CorrectionMatrixEntrywise
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpSubExpTaylorMemExpRemainderInterval
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.InvFactorialBoundsFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.MemExponentialRemainderOfAbsLe
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter

@[expose] public section

/-!
# The correction of a step at one matrix lies in `tieFloat`

`e^{θ P} - 1 - θ (e^P - 1)` for a fraction `θ` of the step: every order `i` of it lies between
zero and `κᵢ Pⁱ/i!`, both in the box `[κᵢ, 0] Pᵢ/i!` of `tieFloat`, and the orders past the series
are within its remainder (`expDiff_mem_correctionMatrixEntrywise`). `mem_tieFloat` is the same for
a matrix that varies, whose chord ends at some point of the powers; here it ends at `e^P`.

## Inputs
* `S` – series
* `P` – matrix of the step
* `θ` – fraction of the step

## Hypotheses
* `h` – the series encloses the exponential of `P`
* `h0` – fraction not negative
* `h1` – fraction at most one

## Conclusion
* the correction lies in the computed interval matrix
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.StepSeries.Encloses.expDiff_mem_tieFloat {S : LinParamSys.StepSeries 𝕋 n}
    {P : Mat ℝ n n} (h : S.Encloses P) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : -- --- CONCL ---
    exp (θ • P) - 1 - θ • (exp P - 1)
      ∈ (LinParamSys.tieFloat S.zonoPowers S.intPowers S.rem).toSet := by -- --- PROOF ---
  obtain ⟨X, hX, hrem⟩ := h.rem_subset
  have hη := h.two_le
  set η := S.zonoPowers.length + S.intPowers.length with hηdef
  -- 1. the powers lie in their boxes
  obtain ⟨Pow, -, -, hPZ, hPI, hPow⟩ :=
    LinParamSys.exists_seriesPowerSets S.zonoPowers S.intPowers
  have hbox : ∀ k, 1 ≤ k → k ≤ η →
      P ^ k ∈ (LinParamSys.seriesPower S.zonoPowers S.intPowers k).toSet := by
    intro k hk1 hk
    refine LinParamSys.mem_seriesPower hPZ hPI hk1 hk ?_
    have h := hPow (fun _ => P) (fun k hk s hs => by
        rw [List.map_const', List.prod_replicate, hs]; exact h.zono_mem k hk)
      (fun k hk s hs => by rw [List.map_const', List.prod_replicate, hs]; exact h.int_mem k hk)
      k hk1 hk (List.replicate k 0) (List.length_replicate ..)
    rwa [List.map_const', List.prod_replicate, List.length_replicate] at h
  -- 2. every order from zero to its extreme lies in the term of `tieFloat`
  set term : ℕ → Interval (Mat 𝕋 n n) := fun i =>
    (Interval.smul (MatExp.invFactorialBounds i).inf (MatExp.invFactorialBounds i).sup
      (Interval.smul (MatExp.corrCoeffLowTight i) FloatOps.zero
        (LinParamSys.seriesPower S.zonoPowers S.intPowers i))).materialiseMat with hterm
  have hends : ∀ i, 2 ≤ i → i ≤ η → (0 : Mat ℝ n n) ∈ (term i).toSet ∧
      (fun j k => Real.MatExp.corrTerm P 1 i j k : Mat ℝ n n) ∈ (term i).toSet := by
    intro i hi2 hi
    have hlow : toReal (MatExp.corrCoeffLowTight (𝕋 := 𝕋) i) ≤ Real.MatExp.corrCoeff i :=
      MatExp.corrCoeffLowTight_le hi2
    have hneg : Real.MatExp.corrCoeff i ≤ 0 := by
      have h := Real.MatExp.corrCoeff_le_sub hi2 (le_refl (0 : ℝ))
      rwa [zero_pow (by omega), sub_zero] at h
    have hw := MatExp.invFactorialBounds_mem (𝕋 := 𝕋) i
    have hin : ∀ c : ℝ, Real.MatExp.corrCoeff i ≤ c → c ≤ 0 →
        ((Nat.factorial i : ℝ))⁻¹ • c • P ^ i ∈ (term i).toSet := fun c hc hc0 => by
      simp only [hterm, Interval.materialiseMat_eq]
      exact Interval.smul_outer hw.1 hw.2 _ (Interval.smul_outer (hlow.trans hc)
        (by rw [toReal_zero]; exact hc0) _ (hbox i (by omega) hi))
    -- zero and the extreme are two of these factors
    refine ⟨by simpa using hin 0 hneg le_rfl, ?_⟩
    have he : (fun j k => Real.MatExp.corrTerm P 1 i j k : Mat ℝ n n)
        = ((Nat.factorial i : ℝ))⁻¹ • Real.MatExp.corrCoeff i • P ^ i := by
      funext j k
      simp only [Real.MatExp.corrTerm, one_pow, mul_one, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact hin _ le_rfl hneg
  -- 3. the fold holds the sums of members of the terms
  have hfold : ∀ (m : ℕ → Mat ℝ n n), (∀ i, i + 2 ≤ η → m i ∈ (term (i + 2)).toSet) →
      ∀ j, j + 2 ≤ η → ∑ i ∈ Finset.range (j + 1), m i ∈ ((List.range j).foldl
        (fun sum k => (Interval.matPlus sum (term (k + 3))).materialiseMat) (term 2)).toSet := by
    intro m hm j
    induction j with
    | zero => intro h; rw [Finset.sum_range_one]; exact hm 0 h
    | succ j ih =>
      intro h
      rw [Finset.sum_range_succ, List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [Interval.materialiseMat_eq]
      exact Interval.matPlus_outer _ _ (ih (by omega)) (hm (j + 1) h)
  -- 4. what lies in `tieFloat`: a sum over the terms with a matrix within the remainder
  set W : Mat ℝ n n := Real.MatExp.expRemainderMat P 1 η with hW
  have hW0 : ∀ i j, 0 ≤ W i j := fun i j =>
    (abs_nonneg _).trans
      (Real.MatExp.exp_sub_expTaylor_mem_expRemainderInterval P zero_le_one η i j)
  have htie : ∀ (m : ℕ → Mat ℝ n n) (E : Mat ℝ n n),
      (∀ i, i + 2 ≤ η → m i ∈ (term (i + 2)).toSet) → (∀ i j, |E i j| ≤ W i j) →
      ∑ i ∈ Finset.range (η - 1), m i + E
        ∈ (LinParamSys.tieFloat S.zonoPowers S.intPowers S.rem).toSet := by
    intro m E hm hE
    unfold LinParamSys.tieFloat
    rw [Interval.materialiseMat_eq]
    refine Interval.matPlus_outer _ _ ?_
      (hrem (Real.MatExp.mem_exponentialRemainder_of_abs_le X η hX hE))
    have h := hfold m hm (η - 2) (by omega)
    rwa [show η - 2 + 1 = η - 1 by omega] at h
  -- 5. the correction lies between two of them
  have hmem : ∀ i, i + 2 ≤ η → ∀ f : ℝ → ℝ, (∀ x, min x 0 ≤ f x ∧ f x ≤ max x 0) →
      (fun j k => f (Real.MatExp.corrTerm P 1 (i + 2) j k) : Mat ℝ n n)
        ∈ (term (i + 2)).toSet := by
    intro i hi f hf
    obtain ⟨hz, hc⟩ := hends (i + 2) (by omega) hi
    refine Real.Interval.mem_mat_iff.mpr fun j k => ?_
    have h2 := Real.Interval.mem_mat_iff.mp hz j k
    have h3 := Real.Interval.mem_mat_iff.mp hc j k
    exact ⟨(le_min h3.1 h2.1).trans (hf _).1, (hf _).2.trans (max_le h3.2 h2.2)⟩
  -- the two ends of the entrywise bound
  have hlo := htie (fun i j k => min (Real.MatExp.corrTerm P 1 (i + 2) j k) 0) (-W)
    (fun i hi => hmem i hi (fun x => min x 0) fun x => ⟨le_rfl, min_le_max⟩)
    (fun i j => by rw [Matrix.neg_apply, abs_neg, abs_of_nonneg (hW0 i j)])
  have hhi := htie (fun i j k => max (Real.MatExp.corrTerm P 1 (i + 2) j k) 0) W
    (fun i hi => hmem i hi (fun x => max x 0) fun x => ⟨min_le_max, le_rfl⟩)
    (fun i j => (abs_of_nonneg (hW0 i j)).le)
  obtain ⟨m, hm⟩ : ∃ m, η = m + 2 := ⟨η - 2, by omega⟩
  have hX' := Real.MatExp.expDiff_mem_correctionMatrixEntrywise P one_pos (m := m) h0 h1
  rw [div_one, one_smul, ← hm] at hX'
  refine Real.Interval.mem_mat_iff.mpr fun j k => ?_
  have hx := Real.Interval.mem_mat_iff.mp hX' j k
  have hl := (Real.Interval.mem_mat_iff.mp hlo j k).1
  have hu := (Real.Interval.mem_mat_iff.mp hhi j k).2
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.neg_apply] at hl hu
  refine ⟨hl.trans (le_of_eq_of_le ?_ hx.1), (le_trans hx.2 (le_of_eq ?_)).trans hu⟩
  · exact (sub_eq_add_neg _ _).symm
  · rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
