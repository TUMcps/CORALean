module

public import CORALean.Global.Float.SumTreeError
public import CORALean.NN.Definitions.AffineReluNet
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

/-!
# A bound computed with rounding, less the margin, is a bound

Interval bound propagation computed at nearest with underflow: the computed lower end of an output
of the box's network, less the margin, is at most that output at every point of the box. A row of a
property is a last layer of the network, so a computed lower bound above the margin proves it.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation
* `n` – number of inputs
* `k` – number of outputs
* `N` – network
* `lo` – lower ends of the box
* `hi` – upper ends of the box
* `x` – point
* `y` – computed ends of the outputs

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hs` – every layer of the box's network has few enough terms for `γ`
* `hl` – the point is at least the lower ends
* `hh` – the point is at most the upper ends
* `h` – the ends are computed

## Conclusion
* the computed lower ends less the margin are at most the outputs
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `(1 + u) ^ k - 1` is at most `γ_k`. -/
private theorem AffineReluNet.aux_pow_le {u : ℝ} (hu : 0 ≤ u) {k : ℕ}
    (hk : (k : ℝ) * u < 1) : -- --- CONCL ---
    (1 + u) ^ k ≤ 1 + gamma u k := by -- --- PROOF ---
  have hd : 0 < 1 - (k : ℝ) * u := by linarith
  have hsum : 1 + gamma u k = 1 / (1 - k * u) := by
    rw [gamma, eq_div_iff hd.ne', add_mul, div_mul_cancel₀ _ hd.ne']
    ring
  rw [hsum, le_div_iff₀ hd]
  -- Bernoulli: `1 - k u ≤ (1 - u) ^ k`
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · simp [h0]
  have hu1 : u ≤ 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast h0
    nlinarith
  have hb : 1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
    simpa [sub_eq_add_neg, mul_comm] using one_add_mul_le_pow (a := -u) (by linarith) k
  calc (1 + u) ^ k * (1 - k * u) ≤ (1 + u) ^ k * (1 - u) ^ k :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (1 - u ^ 2) ^ k := by rw [← mul_pow]; ring
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

/-- The error of one computed entry of a layer. -/
private theorem AffineReluNet.aux_entry {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {n m : ℕ}
    (hs : ((n + 1 : ℕ) : ℝ) * u < 1) {W : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x x' r e : Fin n → ℝ} (hr : ∀ j, |x j| ≤ r j) (he : ∀ j, |x' j - x j| ≤ e j) {i : Fin m}
    {t : SumTree (Option (Fin n))} (hp : t.leaves.Perm Finset.univ.toList) {v : ℝ}
    (h : t.IsComputed u η (terms W b x' i) v) : -- --- CONCL ---
    |v - ((∑ j, W i j * x j) + b i)| ≤ gamma u (n + 1) * ((∑ j, |W i j| * (r j + e j)) + |b i|)
      + (2 * n + 1) * η * (1 + gamma u (n + 1)) + ∑ j, |W i j| * e j := by -- --- PROOF ---
  have hlen : t.leaves.length = n + 1 := by
    simp [hp.length_eq, Finset.length_toList]
  have key := SumTree.abs_computed_sub_le hu hη h
  -- the sums over the order are those over all terms
  rw [hlen, (hp.map _).sum_eq, (hp.map _).sum_eq, Finset.sum_map_toList, Finset.sum_map_toList,
    Fintype.sum_option, Fintype.sum_option] at key
  simp only [terms] at key
  have hpow := AffineReluNet.aux_pow_le hu hs
  have h1 : (1 : ℝ) ≤ (1 + u) ^ (n + 1) := one_le_pow₀ (by linarith)
  have hg : 0 ≤ gamma u (n + 1) := by linarith
  -- the computed magnitudes are at most the exact ones plus the errors
  have hmag : |b i| + ∑ j, |W i j * x' j| ≤ (∑ j, |W i j| * (r j + e j)) + |b i| := by
    rw [add_comm]
    refine add_le_add (Finset.sum_le_sum fun j _ => ?_) le_rfl
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := abs_add_le (x j) (x' j - x j)
    rw [add_sub_cancel] at this
    linarith [hr j, he j]
  -- the error of the input through the weights
  have hin : |(b i + ∑ j, W i j * x' j) - ((∑ j, W i j * x j) + b i)|
      ≤ ∑ j, |W i j| * e j := by
    rw [add_comm (b i), add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (he j) (abs_nonneg _)
  have hround : |v - (b i + ∑ j, W i j * x' j)|
      ≤ gamma u (n + 1) * ((∑ j, |W i j| * (r j + e j)) + |b i|)
        + (2 * n + 1) * η * (1 + gamma u (n + 1)) := by
    refine key.trans (add_le_add ?_ ?_)
    · exact mul_le_mul (by linarith) hmag
        (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hg
    · have : (2 * ((n + 1 : ℕ) : ℝ) - 1) = 2 * n + 1 := by push_cast; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
  exact (abs_sub_le v (b i + ∑ j, W i j * x' j) _).trans (add_le_add hround hin)


/-- Every computed value of the network is within the margin of the exact one. -/
private theorem AffineReluNet.aux_abs_computed_sub_eval_le {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    {n k : ℕ} (N : AffineReluNet n k) (hs : N.IsSmall u) {x x' r e : Fin n → ℝ}
    (hr : ∀ j, |x j| ≤ r j)
    (he : ∀ j, |x' j - x j| ≤ e j) {y : Fin k → ℝ} (h : N.IsComputed u η x' y) : -- --- CONCL ---
    ∀ i, |y i - N.eval x i| ≤ N.margin u η r e i := by -- --- PROOF ---
  -- layer by layer
  induction N with
  | nil n =>
    cases h
    exact he
  | cons W b relu rest ih =>
    cases h with
    | cons hz hrest =>
      refine ih hs.2 (fun i => ?_) (fun i => ?_) hrest
      -- the magnitude of the layer's exact value, the ReLU does not raise it
      · have hv : |(∑ j, W i j * x j) + b i| ≤ (∑ j, |W i j| * r j) + |b i| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hr j) (abs_nonneg _)
        cases relu
        · exact hv
        · simp only [act, if_true]
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le ((le_abs_self _).trans hv) ((abs_nonneg _).trans hv)
      -- its error, the ReLU does not raise it
      · obtain ⟨t, hp, hc⟩ := hz i
        have hentry := AffineReluNet.aux_entry hu hη hs.1 hr he hp hc
        cases relu
        · exact hentry
        · exact (abs_max_sub_max_le_abs _ _ _).trans hentry

/-- The exact ends of the box's network hold the output. -/
private theorem AffineReluNet.aux_eval_double {n k : ℕ} (N : AffineReluNet n k)
    {lo hi x : Fin n → ℝ} (hl : ∀ j, lo j ≤ x j) (hh : ∀ j, x j ≤ hi j) : -- --- CONCL ---
    ∀ i, N.double.eval (Fin.append lo hi) (Fin.castAdd k i) ≤ N.eval x i ∧
      N.eval x i ≤ N.double.eval (Fin.append lo hi) (Fin.natAdd k i) := by -- --- PROOF ---
  induction N with
  | nil n =>
    intro i
    simp only [double, eval, Fin.append_left, Fin.append_right]
    exact ⟨hl i, hh i⟩
  | @cons n m k W b relu rest ih =>
    -- the ends of the layer, then the rest
    set l' : Fin m → ℝ := fun i =>
      act relu ((∑ j, max (W i j) 0 * lo j) + (∑ j, min (W i j) 0 * hi j) + b i) with hl'
    set h' : Fin m → ℝ := fun i =>
      act relu ((∑ j, min (W i j) 0 * lo j) + (∑ j, max (W i j) 0 * hi j) + b i) with hh'
    have mono : Monotone (act relu) := fun a c hac => by
      cases relu
      · exact hac
      · exact max_le_max hac le_rfl
    have hstep : (cons W b relu rest).double.eval (Fin.append lo hi)
        = rest.double.eval (Fin.append l' h') := by
      simp only [double, eval]
      refine congrArg _ (funext fun i => ?_)
      -- the two halves of the outputs, each the sum over the two halves of the inputs
      induction i using Fin.addCases <;>
        simp only [Fin.sum_univ_add, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Fin.append_left,
          Fin.append_right, hl', hh']
    -- each product lies between the products of the ends, by the sign of its weight
    have key : ∀ (i : Fin m) (j : Fin n),
        max (W i j) 0 * lo j + min (W i j) 0 * hi j ≤ W i j * x j ∧
          W i j * x j ≤ min (W i j) 0 * lo j + max (W i j) 0 * hi j := fun i j => by
      rcases le_total 0 (W i j) with hw | hw
      · rw [max_eq_left hw, min_eq_right hw]
        simp only [zero_mul, add_zero, zero_add]
        exact ⟨mul_le_mul_of_nonneg_left (hl j) hw, mul_le_mul_of_nonneg_left (hh j) hw⟩
      · rw [max_eq_right hw, min_eq_left hw]
        simp only [zero_mul, add_zero, zero_add]
        exact ⟨mul_le_mul_of_nonpos_left (hh j) hw, mul_le_mul_of_nonpos_left (hl j) hw⟩
    rw [hstep]
    refine ih (fun i => mono ?_) (fun i => mono ?_)
    · rw [← Finset.sum_add_distrib]
      exact add_le_add (Finset.sum_le_sum fun j _ => (key i j).1) le_rfl
    · rw [← Finset.sum_add_distrib]
      exact add_le_add (Finset.sum_le_sum fun j _ => (key i j).2) le_rfl


-- =======================================  MAIN THEOREM  ======================================= --

theorem AffineReluNet.computed_sub_margin_le {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {n k : ℕ}
    (N : AffineReluNet n k) (hs : N.double.IsSmall u) {lo hi x : Fin n → ℝ} (hl : ∀ j, lo j ≤ x j)
    (hh : ∀ j, x j ≤ hi j) {y : Fin (k + k) → ℝ}
    (h : N.double.IsComputed u η (Fin.append lo hi) y) : -- --- CONCL ---
    ∀ i, y (Fin.castAdd k i)
      - N.double.margin u η (fun j => |Fin.append lo hi j|) (fun _ => 0) (Fin.castAdd k i)
      ≤ N.eval x i := by -- --- PROOF ---
  intro i
  -- the computed end is within the margin of the exact one, which is below the output
  have h1 := N.double.aux_abs_computed_sub_eval_le hu hη hs (x := Fin.append lo hi)
    (x' := Fin.append lo hi) (r := fun j => |Fin.append lo hi j|) (e := fun _ => 0)
    (fun _ => le_rfl) (fun _ => by simp) h (Fin.castAdd k i)
  have h2 := (N.aux_eval_double hl hh i).1
  have h3 := (abs_le.1 h1).2
  linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
