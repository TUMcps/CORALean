module

public import CORALean.Global.Tensor
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A point of the hull of two sets, by few points of each

Every point of the hull of `A ∪ B` in `ℝⁿ` lies on a segment between a convex combination of at most
`max n 2` points of `A` and one of at most `max n 2` points of `B`. Carathéodory gives `n + 1`
points of the union. If both sets have a part in them, neither has more than `n`. If all `n + 1` are
in `A`, take any `b ∈ B`: the vectors from `b` to them are linearly dependent, and along the
dependency one of the weights vanishes while the sum does not grow; what is left over goes to `b`.

## Inputs
* `A` – first set
* `B` – second set
* `m` – number of points
* `x` – point

## Hypotheses
* `hA` – the first set is nonempty
* `hB` – the second set is nonempty
* `hm` – at least `max n 2` points
* `hx` – the point is in the hull of the union

## Conclusion
* the point is on a segment between two such combinations
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Of more than `n` points one is not needed, once any point `b` may take a part. -/
private theorem aux_drop {t : Finset (Vec ℝ n)} (ht : n < t.card) (ht2 : 1 < t.card)
    {x : Vec ℝ n}
    (hx : x ∈ convexHull ℝ (t : Set (Vec ℝ n))) (b : Vec ℝ n) : -- --- CONCL ---
    ∃ i ∈ t, ∃ y ∈ convexHull ℝ ((t.erase i : Finset (Vec ℝ n)) : Set (Vec ℝ n)),
      x ∈ segment ℝ y b := by -- --- PROOF ---
  classical
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
  -- a dependency between the vectors from `b`, with a nonnegative sum
  obtain ⟨g, hg, hsum, i₁, hi₁, hpos⟩ : ∃ g : Vec ℝ n → ℝ, ∑ a ∈ t, g a • (a - b) = 0 ∧
      0 ≤ ∑ a ∈ t, g a ∧ ∃ i ∈ t, 0 < g i := by
    have hdep : ¬ LinearIndependent ℝ (fun a : t => (a : Vec ℝ n) - b) := fun h => by
      have := h.fintype_card_le_finrank
      simp at this
      omega
    obtain ⟨f, hf, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
    let g : Vec ℝ n → ℝ := fun a => if h : a ∈ t then f ⟨a, h⟩ else 0
    have hgf : ∑ a ∈ t, g a • (a - b) = 0 := by
      rw [← Finset.sum_coe_sort, ← hf]
      exact Finset.sum_congr rfl fun a _ => by simp [g]
    have hgj : g j ≠ 0 := by simpa [g] using hj
    -- one of the two signs has a nonnegative sum, and then a positive entry
    have hsign : ∀ g : Vec ℝ n → ℝ, g j ≠ 0 → 0 ≤ ∑ a ∈ t, g a → ∃ i ∈ t, 0 < g i := by
      intro g hgj h0
      by_contra hneg
      push Not at hneg
      have h := (Finset.sum_eq_zero_iff_of_nonpos hneg).mp (le_antisymm
        (Finset.sum_nonpos hneg) h0) j j.2
      exact hgj h
    rcases le_total 0 (∑ a ∈ t, g a) with h | h
    · exact ⟨g, hgf, h, hsign g hgj h⟩
    · refine ⟨fun a => -g a, by simp [hgf], by simpa using h, hsign _ (by simpa using hgj) ?_⟩
      simpa using h
  -- the first weight that vanishes along it
  obtain ⟨i, hi, hmin⟩ := (t.filter fun a => 0 < g a).exists_min_image (fun a => w a / g a)
    ⟨i₁, Finset.mem_filter.mpr ⟨hi₁, hpos⟩⟩
  obtain ⟨hit, hgi⟩ := Finset.mem_filter.mp hi
  set τ := w i / g i
  have hτ : 0 ≤ τ := div_nonneg (hw0 i hit) hgi.le
  set v : Vec ℝ n → ℝ := fun a => w a - τ * g a with hv
  have hv0 : ∀ a ∈ t, 0 ≤ v a := fun a ha => by
    rcases le_or_gt (g a) 0 with h | h
    · have := mul_nonpos_of_nonneg_of_nonpos hτ h
      have := hw0 a ha
      simp only [hv]; linarith
    · have := (le_div_iff₀ h).mp (hmin a (Finset.mem_filter.mpr ⟨ha, h⟩))
      simp only [hv]; linarith
  have hvi : v i = 0 := by simp only [hv, τ]; field_simp; ring
  -- the point, by the new weights
  have hxv : x = b + ∑ a ∈ t, v a • (a - b) := by
    have h1 : ∑ a ∈ t, v a • (a - b) = ∑ a ∈ t, w a • (a - b) - τ • ∑ a ∈ t, g a • (a - b) := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [smul_smul, ← sub_smul]
    rw [h1, hg, smul_zero, sub_zero]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hwx]
    abel
  set σ := ∑ a ∈ t, v a with hσ
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg hv0
  have hσ1 : σ ≤ 1 := by
    have : σ = 1 - τ * ∑ a ∈ t, g a := by
      simp only [hσ, hv, Finset.sum_sub_distrib, hw1, Finset.mul_sum]
    rw [this]; linarith [mul_nonneg hτ hsum]
  have herase : ∀ f : Vec ℝ n → Vec ℝ n, ∑ a ∈ t.erase i, v a • f a = ∑ a ∈ t, v a • f a :=
    fun f => Finset.sum_erase _ (by rw [hvi, zero_smul])
  refine ⟨i, hit, ?_⟩
  rcases hσ0.eq_or_lt with h0 | hσpos
  · -- no weight is left: the point is `b`
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hv0).mp h0.symm
    have hxb : x = b := by
      rw [hxv, Finset.sum_eq_zero fun a ha => by rw [hall a ha, zero_smul], add_zero]
    obtain ⟨k, hk⟩ : (t.erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hit]
      omega
    exact ⟨k, subset_convexHull ℝ _ hk, hxb ▸ right_mem_segment ℝ k x⟩
  · refine ⟨∑ a ∈ t.erase i, (v a / σ) • a, ?_, σ, 1 - σ, hσ0, by linarith, by ring, ?_⟩
    · refine Finset.mem_convexHull'.mpr ⟨fun a => v a / σ, fun a ha =>
        div_nonneg (hv0 a (Finset.mem_of_mem_erase ha)) hσ0, ?_, rfl⟩
      rw [← Finset.sum_div, Finset.sum_erase _ hvi, ← hσ, div_self hσpos.ne']
    · simp only [Finset.smul_sum, smul_smul, mul_div_cancel₀ _ hσpos.ne']
      rw [herase fun a => a, hxv]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← hσ, sub_smul, one_smul]
      abel


-- =======================================  MAIN THEOREM  ======================================= --

theorem exists_few_mem_convexHull_union {A B : Set (Vec ℝ n)} (hA : A.Nonempty)
    (hB : B.Nonempty) {m : ℕ} (hm : max n 2 ≤ m) {x : Vec ℝ n}
    (hx : x ∈ convexHull ℝ (A ∪ B)) : -- --- CONCL ---
    ∃ s t : Finset (Vec ℝ n), (s : Set (Vec ℝ n)) ⊆ A ∧ (t : Set (Vec ℝ n)) ⊆ B ∧
      s.card ≤ m ∧ t.card ≤ m ∧ ∃ y ∈ convexHull ℝ (s : Set (Vec ℝ n)),
        ∃ z ∈ convexHull ℝ (t : Set (Vec ℝ n)), x ∈ segment ℝ y z := by -- --- PROOF ---
  classical
  obtain ⟨hn, h2⟩ := max_le_iff.mp hm
  -- all points in one of the sets: one of them goes for a point of the other
  have hone : ∀ {C D : Set (Vec ℝ n)}, D.Nonempty → ∀ u : Finset (Vec ℝ n),
      (u : Set (Vec ℝ n)) ⊆ C → u.card ≤ n + 1 → x ∈ convexHull ℝ (u : Set (Vec ℝ n)) →
      ∃ s t : Finset (Vec ℝ n), (s : Set (Vec ℝ n)) ⊆ C ∧ (t : Set (Vec ℝ n)) ⊆ D ∧
        s.card ≤ m ∧ t.card ≤ m ∧ ∃ y ∈ convexHull ℝ (s : Set (Vec ℝ n)),
          ∃ z ∈ convexHull ℝ (t : Set (Vec ℝ n)), x ∈ segment ℝ y z := by
    rintro C D ⟨b, hb⟩ u huC hcard hxu
    have hb' : ((({b} : Finset (Vec ℝ n))) : Set (Vec ℝ n)) ⊆ D := by simpa using hb
    rcases le_or_gt u.card m with hle | hlt
    · exact ⟨u, {b}, huC, hb', hle, by simp; omega, x, hxu, b, by simp, left_mem_segment ℝ x b⟩
    · obtain ⟨i, hi, y, hy, hxy⟩ := aux_drop (by omega) (by omega) hxu b
      exact ⟨u.erase i, {b}, (Finset.coe_subset.mpr (Finset.erase_subset _ _)).trans huC, hb',
        by rw [Finset.card_erase_of_mem hi]; omega, by simp; omega, y, hy, b, by simp, hxy⟩
  -- Carathéodory's points, split by the set they come from
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨u, huAB, hai, hxu⟩ := hx
  have hcard : u.card ≤ n + 1 := by
    have := hai.card_le_finrank_succ
    simpa using this.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  set s := u.filter (· ∈ A) with hs
  set t := u.filter (· ∉ A) with ht
  have hst : s ∪ t = u := Finset.filter_union_filter_not_eq _ _
  have hsA : (s : Set (Vec ℝ n)) ⊆ A := fun a ha => (Finset.mem_filter.mp ha).2
  have htB : (t : Set (Vec ℝ n)) ⊆ B := fun a ha =>
    (huAB (Finset.mem_filter.mp ha).1).resolve_left (Finset.mem_filter.mp ha).2
  -- an empty part, or at most `n` points in each
  rcases s.eq_empty_or_nonempty with hs0 | hs0
  · obtain ⟨t', s', h1, h2, h3, h4, z, hz, y, hy, hxy⟩ := hone hA t htB
      (by rw [← hst, hs0, Finset.empty_union] at hcard; exact hcard)
      (by rw [← hst, hs0, Finset.empty_union] at hxu; exact hxu)
    exact ⟨s', t', h2, h1, h4, h3, y, hy, z, hz, segment_symm ℝ z y ▸ hxy⟩
  rcases t.eq_empty_or_nonempty with ht0 | ht0
  · exact hone hB s hsA (by rw [← hst, ht0, Finset.union_empty] at hcard; exact hcard)
      (by rw [← hst, ht0, Finset.union_empty] at hxu; exact hxu)
  · have hsum : s.card + t.card = u.card := Finset.card_filter_add_card_filter_not _
    have := hs0.card_pos
    have := ht0.card_pos
    rw [← hst, Finset.coe_union, convexHull_union (by simpa using hs0) (by simpa using ht0),
      mem_convexJoin] at hxu
    obtain ⟨y, hy, z, hz, hxy⟩ := hxu
    exact ⟨s, t, hsA, htB, by omega, by omega, y, hy, z, hz, hxy⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
