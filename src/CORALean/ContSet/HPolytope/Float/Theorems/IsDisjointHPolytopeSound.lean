module

public import CORALean.ContSet.HPolytope.Float.Operations.IsDisjointHPolytope
public import CORALean.ContSet.HPolytope.Float.Theorems.Basic
public import CORALean.ContSet.HPolytope.Float.Theorems.ErrFreeOfIsErrFree
public import CORALean.ContSet.HPolytope.Real.Theorems.MemIntersection
public import CORALean.ContSet.HPolytope.Real.Theorems.MemSlabIff

@[expose] public section

/-!
# A certificate that two polytopes share no point is right

## Inputs
* `P₁` – first polytope
* `P₂` – second polytope

## Hypotheses
* `h` – the check answered `true`

## Conclusion
* no point lies in both
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A point of an error free polytope satisfies the rows read in ℚ. -/
private lemma aux_rows {P : HPolytope 𝕋 (Vec 𝕋 n)} (hP : P.isErrFree = true) {x : Vec ℝ n}
    (hx : x ∈ P.toSet) : -- --- CONCL ---
    ∀ i, ∑ j, (P.step_farkasRows i j : ℝ) * x j ≤ (P.step_farkasRhs i : ℝ) := by -- --- PROOF ---
  -- without slacks and error box the set is that of the stored rows
  have hfree := HPolytope.errFree_of_isErrFree hP
  rw [HPolytope.toSet_eq_nominal hfree.1, HPolytope.nominal,
    Real.HPolytope.mem_intersection_iff, Real.HPolytope.mem_ineqs_iff,
    Real.HPolytope.mem_slab_iff] at hx
  obtain ⟨hle, heq⟩ := hx
  have hb : toRealVec P.b_error = 0 := funext hfree.2.1
  have hbe : toRealVec P.be_error = 0 := funext hfree.2.2
  simp only [hb, hbe, abs_zero, add_zero, sub_zero] at hle heq
  have hcast : ∀ a : 𝕋, ((ToRat.toRat a : ℚ) : ℝ) = toReal a := ToRat.toReal_toRat
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
  all_goals
    simp only [HPolytope.step_farkasRows, HPolytope.step_farkasRhs, Fin.append_left,
      Fin.append_right, Rat.cast_neg, hcast, neg_mul, Finset.sum_neg_distrib]
  · simpa [Matrix.mulVec, dotProduct, toRealMat, toRealVec] using hle i
  · simpa [Matrix.mulVec, dotProduct, toRealMat, toRealVec] using (heq i).2
  · simpa [Matrix.mulVec, dotProduct, toRealMat, toRealVec] using neg_le_neg (heq i).1

/-- Weights that pass the check refute a solution. -/
private lemma aux_farkas {k : ℕ} {A : Fin k → Fin n → ℚ} {b : Fin k → ℚ}
    (h : HPolytope.step_farkas A b = true) (x : Vec ℝ n) : -- --- CONCL ---
    ¬ ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ) := by -- --- PROOF ---
  intro hx
  unfold HPolytope.step_farkas at h
  simp only at h
  split at h
  · cases h
  rename_i w _
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hy, hA⟩, hb⟩ := h
  -- the weighted rows add up to `0 · x`, the weighted right-hand sides to a negative number
  have hsum : ∑ i, (w i.castSucc : ℝ) * ∑ j, (A i j : ℝ) * x j
      ≤ ∑ i, (w i.castSucc : ℝ) * (b i : ℝ) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (by exact_mod_cast hy i)
  have hzero : ∑ i, (w i.castSucc : ℝ) * ∑ j, (A i j : ℝ) * x j = 0 := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul, show ∑ i, (w i.castSucc : ℝ) * (A i j : ℝ) = 0 by
      exact_mod_cast hA j, zero_mul]
  have hneg : ∑ i, (w i.castSucc : ℝ) * (b i : ℝ) < 0 := by exact_mod_cast hb
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

/-- Two polytopes that the check separates share no point. -/
theorem HPolytope.isDisjointHPolytope_sound {P₁ P₂ : HPolytope 𝕋 (Vec 𝕋 n)}
    (h : P₁.isDisjointHPolytope P₂ = true) : -- --- CONCL ---
    Disjoint P₁.toSet P₂.toSet := by -- --- PROOF ---
  simp only [HPolytope.isDisjointHPolytope, Bool.and_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, hf⟩ := h
  refine Set.disjoint_left.2 fun x hx₁ hx₂ => aux_farkas hf x fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa only [Fin.append_left] using aux_rows h₁ hx₁ i
  · simpa only [Fin.append_right] using aux_rows h₂ hx₂ i

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
