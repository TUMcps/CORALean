module

public import CORALean.ContSet.HPolytope.Float.Operations.CheckDifference
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Pieces that pass the check lie in the difference

## Inputs
* `tol` – tolerance on a row
* `M` – bound of the coordinates
* `pieces` – the pieces
* `P` – the minuend
* `S` – the subtrahend
* `wit` – the witness
* `k` – a piece
* `x` – a point

## Hypotheses
* `h` – the check passes
* `hx` – the point satisfies the rows of a piece
* `hM` – the point lies in the box

## Conclusion
* the point satisfies every row of `P` up to `tol` and is on or beyond a row of `S` up to `tol`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A row that the multipliers prove holds on the piece within the box. -/
private theorem HPolytope.aux_implied {tol M β : ℚ} {R : List ((Fin n → ℚ) × ℚ)} {a : Fin n → ℚ}
    {μ : List ℚ} (h : HPolytope.step_implied tol M R a β μ = true) (x : Fin n → ℝ)
    (hx : ∀ r ∈ R, ∑ i, (r.1 i : ℝ) * x i ≤ r.2) (hM : ∀ i, |x i| ≤ M) : -- --- CONCL ---
    ∑ i, (a i : ℝ) * x i ≤ β + tol := by -- --- PROOF ---
  simp only [HPolytope.step_implied, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h⟩ := h
  -- the multipliers are nonnegative
  have hg : ∀ j : ℕ, (0 : ℝ) ≤ μ.getD j 0 := fun j => by
    have : 0 ≤ μ.getD j 0 := by
      rw [List.getD_eq_getElem?_getD]
      rcases hj : μ[j]? with _ | c
      · simp
      · simpa using h0 c (List.mem_of_getElem? hj)
    exact_mod_cast this
  -- the row is the combination of the rows plus a residual
  set res : Fin n → ℚ := fun i => a i - ∑ j : Fin R.length, μ.getD j 0 * R[j].1 i with hres
  have e : ∑ i, (a i : ℝ) * x i =
      (∑ j : Fin R.length, (μ.getD j 0 : ℝ) * ∑ i, (R[j].1 i : ℝ) * x i) +
        ∑ i, (res i : ℝ) * x i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j : Fin R.length, (μ.getD j 0 : ℝ) * ((R[j].1 i : ℝ) * x i) =
        (∑ j : Fin R.length, (μ.getD j 0 : ℝ) * (R[j].1 i : ℝ)) * x i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hres]
    push_cast
    ring
  -- the combination is bounded by the offsets
  have h1 : ∑ j : Fin R.length, (μ.getD j 0 : ℝ) * ∑ i, (R[j].1 i : ℝ) * x i ≤
      ∑ j : Fin R.length, (μ.getD j 0 : ℝ) * (R[j].2 : ℝ) :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hx _ (List.getElem_mem _)) (hg j)
  -- the residual by the box
  have h2 : ∑ i, (res i : ℝ) * x i ≤ (M : ℝ) * ∑ i, |(res i : ℝ)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc (res i : ℝ) * x i ≤ |(res i : ℝ) * x i| := le_abs_self _
      _ = |(res i : ℝ)| * |x i| := abs_mul _ _
      _ ≤ |(res i : ℝ)| * M := mul_le_mul_of_nonneg_left (hM i) (abs_nonneg _)
      _ = _ := mul_comm _ _
  have h3 := (Rat.cast_le (K := ℝ)).mpr h
  rw [Rat.cast_add, Rat.cast_add, Rat.cast_mul, Rat.cast_sum, Rat.cast_sum] at h3
  simp only [Rat.cast_mul, Rat.cast_abs] at h3
  change _ + (M : ℝ) * ∑ i, |(res i : ℝ)| ≤ _ at h3
  rw [e]
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem HPolytope.checkDifference_sound {tol M : ℚ} {pieces : List (List ((Fin n → ℚ) × ℚ))}
    {P S : List ((Fin n → ℚ) × ℚ)} {wit : List (List (List ℚ) × ℕ × List ℚ)}
    (h : HPolytope.checkDifference tol M pieces P S wit = true) (k : Fin pieces.length)
    (x : Fin n → ℝ) (hx : ∀ r ∈ pieces[k], ∑ i, (r.1 i : ℝ) * x i ≤ r.2)
    (hM : ∀ i, |x i| ≤ M) : -- --- CONCL ---
    (∀ r ∈ P, ∑ i, (r.1 i : ℝ) * x i ≤ r.2 + tol) ∧
      ∃ r ∈ S, (r.2 : ℝ) - tol ≤ ∑ i, (r.1 i : ℝ) * x i := by -- --- PROOF ---
  simp only [HPolytope.checkDifference, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, h⟩ := h
  obtain ⟨hP, j, _, hS⟩ := h k
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hr
    exact HPolytope.aux_implied (hP ⟨m, hm⟩) x hx hM
  · refine ⟨S[j], List.getElem_mem _, ?_⟩
    have := HPolytope.aux_implied hS x hx hM
    simp only [Pi.neg_apply, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib] at this
    linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
