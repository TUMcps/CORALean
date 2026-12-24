module

public import CORALean.ContDynamics.LinearARX.Definitions.IsOutputMap
public import CORALean.ContDynamics.LinearARX.Operations.GeneralOutputFloat
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPowOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.MtimesMem
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter

@[expose] public section

/-!
# The general output model holds matrices that give the outputs

For every time point real matrices in the interval ones give the output of every run of the model
(`IsOutputMap`), by the recursion of the model on the matrices. An outer statement.

## Inputs
* `sys` – ARX system
* `K` – number of time points
* `k` – time point

## Hypotheses
* `hk` – `k` is a time point of the result

## Conclusion
* exact maps lie in the interval matrices
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q m p : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Real matrices in the boxes `M` that give the output `y(k)`. -/
private def LinearARX.aux_Good (sys : LinearARX 𝕋 q m p) (K k : ℕ)
    (M : LinearARX.OutputMaps 𝕋 q m p) : Prop :=
  ∃ C D, C ∈ M.C.toSet ∧ (∀ j, D j ∈ (M.D j).toSet) ∧ sys.IsOutputMap K k C D

private theorem LinearARX.aux_zero_mem {r c : ℕ} : (0 : Mat ℝ r c)
    ∈ (LinearARX.step_zeroMat (𝕋 := 𝕋) r c).toSet := fun p => by
  show toReal (zero : 𝕋) ≤ 0 ∧ (0 : ℝ) ≤ toReal (zero : 𝕋)
  rw [toReal_zero]; exact ⟨le_rfl, le_rfl⟩

/-- The fold holds the start plus the sum of the products. -/
private theorem LinearARX.aux_fold_mem {c : ℕ} (A : Fin p → Mat 𝕋 q q)
    (P : Fin p → Interval (Mat 𝕋 q c)) (R : Fin p → Mat ℝ q c) (hR : ∀ i, R i ∈ (P i).toSet) :
    ∀ (l : List (Fin p)) (acc : Interval (Mat 𝕋 q c)) (M : Mat ℝ q c), M ∈ acc.toSet →
      M + (l.map fun i => toRealMat (A i) * R i).sum ∈ (l.foldl (fun acc i =>
        (Interval.matPlus acc (Interval.matMul (Interval.point (A i)) (P i))).materialiseMat)
          acc).toSet
  | [], _, _, h => by simpa using h
  | i :: l, acc, M, h => by
    rw [List.map_cons, List.sum_cons, ← add_assoc]
    refine LinearARX.aux_fold_mem A P R hR l _ _ ?_
    show _ ∈ (Interval.materialiseMat _).toSet
    rw [Interval.materialiseMat_eq]
    exact Interval.matPlus_outer _ _ h (Interval.matMul_outer _ _ (Interval.mem_point _) (hR i))

/-- A given output is selected from the first `p` outputs. -/
private theorem LinearARX.aux_given_good (sys : LinearARX 𝕋 q m p) (K k : ℕ)
    (hk : k < p) : -- --- CONCL ---
    sys.aux_Good K k (LinearARX.step_givenMaps k) := by -- --- PROOF ---
  refine ⟨_, fun _ => 0, Interval.mem_point _, fun _ => LinearARX.aux_zero_mem, fun y u _ => ?_⟩
  funext i
  simp only [zero_mulVec, Finset.sum_const_zero, add_zero]
  show y k i = ∑ s : Fin (p * q), toReal (if (finProdFinEquiv.symm s).1.val = k
    ∧ (finProdFinEquiv.symm s).2 = i then (one : 𝕋) else zero) * LinearARX.stack p y 0 s
  -- the one entry of the row that is not zero
  rw [Finset.sum_eq_single (finProdFinEquiv ((⟨k, hk⟩ : Fin p), i))]
  · simp [LinearARX.stack, toReal_one]
  · intro s _ hs
    rw [if_neg, toReal_zero, zero_mul]
    rintro ⟨h1, h2⟩
    have e : finProdFinEquiv.symm s = (⟨k, hk⟩, i) := Prod.ext (Fin.ext h1) h2
    exact hs (by rw [← e, Equiv.apply_symm_apply])
  · simp

/-- The recursion of the model carries the maps of the `p` time points before to the next. -/
private theorem LinearARX.aux_next_good (sys : LinearARX 𝕋 q m p) {K k : ℕ} (hk : p ≤ k)
    (hK : k < K) (prev : Fin p → LinearARX.OutputMaps 𝕋 q m p)
    (h : ∀ i : Fin p, sys.aux_Good K (k - (i + 1)) (prev i)) : -- --- CONCL ---
    sys.aux_Good K k (sys.step_nextMaps K k prev) := by -- --- PROOF ---
  choose C D hC hD hM using h
  -- the matrices of the inputs that enter at `k` itself
  let B : ℕ → Mat ℝ q m := fun j =>
    if h : j ≤ k ∧ k - j < p + 1 then toRealMat (sys.Bbar ⟨k - j, h.2⟩) else 0
  refine ⟨0 + ((List.finRange p).map fun i => toRealMat (sys.Abar i) * C i).sum,
    fun j => if j < K then B j + ((List.finRange p).map fun i =>
      toRealMat (sys.Abar i) * D i j).sum else 0,
    LinearARX.aux_fold_mem sys.Abar _ _ hC _ _ _ LinearARX.aux_zero_mem, fun j => ?_, ?_⟩
  · -- the boxes of the inputs
    simp only [LinearARX.step_nextMaps]
    split_ifs with hj
    · simp only [Vector.getElem_ofFn]
      refine LinearARX.aux_fold_mem sys.Abar _ _ (fun i => hD i j) _ _ _ ?_
      simp only [B]
      split_ifs
      exacts [Interval.mem_point _, LinearARX.aux_zero_mem]
    · exact LinearARX.aux_zero_mem
  · -- the output of a run
    intro y u hy
    have hs := fun i => hM i y u hy
    rw [hy k hk]
    simp only [zero_add, ← List.ofFn_eq_map, List.sum_ofFn]
    -- the inputs of the step itself
    have hB : ∑ j : Fin (p + 1), toRealMat (sys.Bbar j) *ᵥ u (k - j)
        = ∑ j ∈ Finset.range K, B j *ᵥ u j := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image fun j : Fin (p + 1) => k - j.val)]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hj := j.isLt
          have e : k - (k - j.val) = j.val := by omega
          simp only [B, dif_pos (show k - j.val ≤ k ∧ k - (k - j.val) < p + 1 by omega), e]
        · intro a _ b _ hab
          have := a.isLt; have := b.isLt
          exact Fin.ext (by simp only at hab; omega)
      · intro j hj
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (by omega)
      · intro j _ hj
        have : ¬(j ≤ k ∧ k - j < p + 1) := fun hc => hj (Finset.mem_image.mpr
          ⟨⟨k - j, hc.2⟩, Finset.mem_univ _, by simp only; omega⟩)
        simp only [B, dif_neg this, zero_mulVec]
    rw [hB, Matrix.sum_mulVec]
    -- the outputs before by their own maps
    have hA : ∑ i : Fin p, toRealMat (sys.Abar i) *ᵥ y (k - (i + 1))
        = ∑ i : Fin p, (toRealMat (sys.Abar i) * C i) *ᵥ LinearARX.stack p y 0
          + ∑ j ∈ Finset.range K, (∑ i : Fin p, toRealMat (sys.Abar i) * D i j) *ᵥ u j := by
      simp only [Matrix.sum_mulVec]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs i, mulVec_add, mulVec_mulVec, mulVec_sum]
      simp only [mulVec_mulVec]
    rw [hA, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos (Finset.mem_range.mp hj), add_mulVec, add_comm]

/-- The table before `k` has the maps of every time point before `k`. -/
private theorem LinearARX.aux_table_good (sys : LinearARX 𝕋 q m p) (K : ℕ) : ∀ k ≤ K,
    (sys.step_mapsBefore K k).length = k ∧ ∀ i < k, ∀ d,
      sys.aux_Good K (k - (i + 1)) ((sys.step_mapsBefore K k).getD i d)
  | 0, _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | k + 1, hk => by
    obtain ⟨hl, ih⟩ := LinearARX.aux_table_good sys K k (by omega)
    refine ⟨by simp only [LinearARX.step_mapsBefore, List.length_cons, hl], fun i hi d => ?_⟩
    cases i with
    | zero =>
      simp only [LinearARX.step_mapsBefore, List.getD_cons_zero, Nat.zero_add,
        Nat.add_sub_cancel]
      split_ifs with hp
      · exact LinearARX.aux_given_good sys K k hp
      · exact LinearARX.aux_next_good sys (by omega) (by omega) _ fun i =>
          ih i (by have := i.isLt; omega) _
    | succ i =>
      simp only [LinearARX.step_mapsBefore, List.getD_cons_succ]
      have := ih i (by omega) d
      rwa [show k + 1 - (i + 1 + 1) = k - (i + 1) by omega]


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearARX.generalOutputFloat_outer (sys : LinearARX 𝕋 q m p) {K k : ℕ}
    (hk : k < (sys.generalOutputFloat K).length) : -- --- CONCL ---
    ∃ C D, C ∈ ((sys.generalOutputFloat K)[k]).C.toSet
      ∧ (∀ j, D j ∈ (((sys.generalOutputFloat K)[k]).D j).toSet)
        ∧ sys.IsOutputMap K k C D := by -- --- PROOF ---
  obtain ⟨hl, h⟩ := LinearARX.aux_table_good sys K K le_rfl
  have hk' : k < K := by
    rw [LinearARX.generalOutputFloat, List.length_reverse, hl] at hk; exact hk
  have := h (K - 1 - k) (by omega) (LinearARX.step_givenMaps 0)
  have e : (sys.generalOutputFloat K)[k]
      = (sys.step_mapsBefore K K).getD (K - 1 - k) (LinearARX.step_givenMaps 0) := by
    simp only [LinearARX.generalOutputFloat, List.getElem_reverse, hl]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  rw [e]
  rwa [show K - (K - 1 - k + 1) = k by omega] at this

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
