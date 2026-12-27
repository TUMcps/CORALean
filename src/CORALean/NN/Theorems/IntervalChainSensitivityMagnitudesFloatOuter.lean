module

public import CORALean.NN.Operations.IntervalChainSensitivityMagnitudes
public import CORALean.NN.Operations.IntervalChainSensitivityMagnitudesFloat
public import CORALean.NN.Theorems.IntervalChainSensitivityStackFloatOuter

@[expose] public section

/-!
# The float sums and maxima of the Jacobians enclose the real ones

At every point of the box: per input the largest `|Sᵢⱼ|` over the outputs, at least the floor, and
per activation the sums `∑ᵢ |Sᵢⱼ|` and the largest `|Sᵢⱼ|`, at least the floor
(`Real.IntervalChain.sensitivityMagnitudes`). A ReLU network has no hypothesis left beyond its chain
(`IntervalChain.ofReluLayers_encloses`).

## Inputs
* `n` – input width
* `k` – output width
* `c` – float interval chain
* `r` – real interval chain
* `φ` – the floor

## Hypotheses
* `hc` – the float chain stands for the real chain

## Conclusion
* each real sum and each real maximum lies in its float box
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The absolute value lies between its two ends. -/
private theorem IntervalChain.aux_abs {lo hi : 𝕋} {a : ℝ} (h₁ : toReal lo ≤ a)
    (h₂ : a ≤ toReal hi) : -- --- CONCL ---
    toReal (IntervalChain.step_absDown lo hi) ≤ |a| ∧
      |a| ≤ toReal (IntervalChain.step_absUp lo hi) := by -- --- PROOF ---
  simp only [IntervalChain.step_absDown, IntervalChain.step_absUp, toReal_maximum, toReal_neg,
    toReal_zero]
  exact ⟨max_le (max_le (h₁.trans (le_abs_self a)) ((neg_le_neg h₂).trans (neg_le_abs a)))
    (abs_nonneg a), abs_le'.2 ⟨h₂.trans (le_max_right _ _),
      (neg_le_neg h₁).trans (le_max_left _ _)⟩⟩

/-- A left fold of the exact maximum, read in ℝ. -/
private theorem IntervalChain.aux_foldl {k : ℕ} (a : Fin k → 𝕋) (l : List (Fin k))
    (φ : 𝕋) :
    toReal (l.foldl (fun t i => maximum t (a i)) φ) =
      l.foldl (fun t i => max t (toReal (a i))) (toReal φ) := by
  induction l generalizing φ with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, List.foldl_cons, ih, toReal_maximum]

/-- The bounds of a left fold of maxima: it is the least number above the start and all values. -/
private theorem IntervalChain.aux_foldl_le {k : ℕ} (a : Fin k → ℝ) (l : List (Fin k))
    (φ z : ℝ) :
    l.foldl (fun t i => max t (a i)) φ ≤ z ↔ φ ≤ z ∧ ∀ i ∈ l, a i ≤ z := by
  induction l generalizing φ with
  | nil => simp
  | cons i l ih => rw [List.foldl_cons, ih, max_le_iff, List.forall_mem_cons, and_assoc]

/-- The largest value reads as the real one: the maximum rounds nothing. -/
private theorem IntervalChain.aux_top {k : ℕ} (φ : 𝕋) (a : Fin k → 𝕋) :
    toReal (IntervalChain.step_top φ a) =
      Finset.univ.fold max (toReal φ) fun i => toReal (a i) := by
  refine eq_of_forall_ge_iff fun z => ?_
  rw [IntervalChain.step_top, IntervalChain.aux_foldl, IntervalChain.aux_foldl_le,
    Finset.fold_max_le]
  simp

/-- The largest value of a column grows with the values. -/
private theorem IntervalChain.aux_fold_mono {k : ℕ} (φ : ℝ) {a b : Fin k → ℝ}
    (h : ∀ i, a i ≤ b i) :
    Finset.univ.fold max φ a ≤ Finset.univ.fold max φ b := by
  have hb := (Finset.fold_max_le (s := Finset.univ) (f := b) (b := φ) _).1 le_rfl
  exact (Finset.fold_max_le _).2 ⟨hb.1, fun i hi => (h i).trans (hb.2 i hi)⟩

/-- One matrix: its columns' sums and largest entries lie in the boxes. -/
private theorem IntervalChain.aux_magnitudes {k m : ℕ} (φ : 𝕋) {S : Interval (Mat 𝕋 k m)}
    {M : Mat ℝ k m} (hM : M ∈ S.toSet) : -- --- CONCL ---
    (fun j => ∑ i, |M i j|) ∈ (IntervalChain.step_magnitudes φ S).1.toSet ∧
      (fun j => Finset.univ.fold max (toReal φ) fun i => |M i j|) ∈
        (IntervalChain.step_magnitudes φ S).2.toSet := by -- --- PROOF ---
  have h := fun i j => IntervalChain.aux_abs (hM (i, j)).1 (hM (i, j)).2
  refine ⟨fun j => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
  · exact (sumDown_le_sum _).trans (Finset.sum_le_sum fun i _ => (h i j).1)
  · exact (Finset.sum_le_sum fun i _ => (h i j).2).trans (sum_le_sumUp _)
  · exact (IntervalChain.aux_top φ _).le.trans (IntervalChain.aux_fold_mono _ fun i => (h i j).1)
  · exact (IntervalChain.aux_fold_mono _ fun i => (h i j).2).trans (IntervalChain.aux_top φ _).ge


-- =======================================  MAIN THEOREM  ======================================= --

theorem IntervalChain.sensitivityMagnitudes_outer {n k : ℕ} {c : IntervalChain 𝕋 n k}
    {r : Real.IntervalChain n k} (hc : c.Encloses r) (φ : 𝕋) : -- --- CONCL ---
    ∀ (X : Interval (Vec 𝕋 n)) (x : Vec ℝ n), x ∈ X.toSet →
      (r.sensitivityMagnitudes (toReal φ) x).1 ∈ (c.sensitivityMagnitudes φ X).1.toSet ∧
      List.Forall₂ (fun s t => ∃ sums largest : Vec ℝ s.1, t = ⟨s.1, sums, largest⟩ ∧
          sums ∈ s.2.1.toSet ∧ largest ∈ s.2.2.toSet)
        (c.sensitivityMagnitudes φ X).2
        (r.sensitivityMagnitudes (toReal φ) x).2 := by -- --- PROOF ---
  intro X x hx
  -- the Jacobians lie in their boxes, then matrix by matrix
  obtain ⟨h₁, h₂⟩ := IntervalChain.sensitivityStack_outer hc X x hx
  refine ⟨(IntervalChain.aux_magnitudes φ h₁).2, ?_⟩
  refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (h₂.imp ?_))
  rintro ⟨m, S⟩ _ ⟨M, rfl, hM⟩
  exact ⟨_, _, rfl, IntervalChain.aux_magnitudes φ hM⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
