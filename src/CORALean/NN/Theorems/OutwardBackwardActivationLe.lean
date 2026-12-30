module

public import CORALean.Global.Float.SumTreeErrorLinear
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# What a backward pass loses at an activation

A row `λ` over the activation's output takes the line below the activation where it is positive and
the line above where it is negative; a split adds its multiplier `μ`. The computed row over the
activation's input and the two computed constants, less the loss, bound the exact row from below.
The loss is the sizes of `λ` and `μ` times the shares `E` and `F` of the neurons, and what products
lose by a flush to zero. The offsets of the lines may be rounded once themselves. For a ReLU,
`outwardReluUpper_le` gives the line above (hypothesis `hy`).

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `n` – number of neurons
* `lam` – row over the outputs
* `μ` – multipliers of the split
* `al` – slopes below
* `ol` – offsets below
* `ah` – slopes above
* `oh` – offsets above
* `a` – larger sizes of the slopes
* `o` – larger sizes of the offsets
* `m` – sizes of the inputs
* `E` – shares of the neurons
* `F` – shares of the neurons for the multipliers
* `s` – orders of the coefficients' sums
* `sl` – order of the lower constant's sum
* `sh` – order of the upper constant's sum
* `lam'` – computed row over the inputs
* `cl` – computed constant of the lines below
* `ch` – computed constant of the lines above
* `z` – inputs
* `y` – outputs

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hn` – few enough neurons for the formula
* `hal` – `a` bounds the slopes below
* `hah` – and those above
* `hol` – `o` bounds the offsets below
* `hoh` – and those above
* `hE` – the share of a neuron holds `n + 2` roundings of the sizes of its lines and those of its
  offsets
* `hF` – and of its input for the multipliers
* `hs` – a coefficient sums the two slopes' products and the multiplier, if there is one
* `hsl` – the lower constant sums all products
* `hsh` – and so does the upper one
* `hlam` – the row is computed
* `hcl` – the lower constant is computed
* `hch` – the upper constant is computed
* `hz` – the inputs are within their sizes
* `hy` – the outputs lie between the lines, up to the rounding of the offsets

## Conclusion
* the computed row and constants, less the loss, are at most the row at the outputs and the
  multipliers at the inputs
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The error of one coefficient at an input of size `m`. -/
private theorem aux_coefficient {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : ((n : ℝ) + 2) * u ≤ 1 / 1024) {p q μ v z m : ℝ} {s : SumTree (Fin 3)}
    (hs : s.leaves.Perm [0, 1, 2] ∨ s.leaves.Perm [0, 1] ∧ μ = 0)
    (hv : s.IsComputed u η ![p, q, μ] v) (hz : |z| ≤ m) : -- --- CONCL ---
    |(v - (p + q + μ)) * z|
      ≤ 1024 / 1023 * ((n + 2) * u) * (|p| + |q| + |μ|) * m + 6 * η * m := by -- --- PROOF ---
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h3 : ((3 : ℕ) : ℝ) * u ≤ (n + 2) * u :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) hu
  -- the sum of the two or three terms
  have hl : s.leaves.length ≤ 3 := by
    rcases hs with h | ⟨h, -⟩ <;> simp [h.length_eq]
  have e1 : (s.leaves.map ![p, q, μ]).sum = p + q + μ := by
    rcases hs with h | ⟨h, h0⟩
    · simp [(h.map _).sum_eq, add_assoc]
    · simp [(h.map _).sum_eq, h0]
  have e2 : (s.leaves.map fun i => |(![p, q, μ] : Fin 3 → ℝ) i|).sum = |p| + |q| + |μ| := by
    rcases hs with h | ⟨h, h0⟩
    · simp [(h.map _).sum_eq, add_assoc]
    · simp [(h.map _).sum_eq, h0]
  have key := SumTree.abs_computed_sub_le_linear hu hη (h3.trans hn) hv hl
  rw [e1, e2] at key
  have h4 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1024 / 1023))
    (by positivity : 0 ≤ |p| + |q| + |μ|)
  have h5 : |v - (p + q + μ)| ≤ 1024 / 1023 * ((n + 2) * u) * (|p| + |q| + |μ|) + 6 * η := by
    push_cast at key h4
    linarith
  rw [abs_mul, ← add_mul]
  exact mul_le_mul h5 hz (abs_nonneg _) (by positivity)

/-- The error of one constant. -/
private theorem aux_constant {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : ((n : ℝ) + 2) * u ≤ 1 / 1024) {f : Fin n → ℝ} {s : SumTree (Fin n)}
    (hs : s.leaves.Perm Finset.univ.toList) {v : ℝ} (h : s.IsComputed u η f v) : -- --- CONCL ---
    v ≤ ∑ i, f i + 1024 / 1023 * ((n + 2) * u) * (∑ i, |f i|) + 4 * n * η := by -- --- PROOF ---
  have hl : s.leaves.length = n := by simp [hs.length_eq]
  have h1 : (n : ℝ) * u ≤ (n + 2) * u := mul_le_mul_of_nonneg_right (by linarith) hu
  have key := SumTree.abs_computed_sub_le_linear hu hη (h1.trans hn) h hl.le
  rw [(hs.map _).sum_eq, (hs.map _).sum_eq, Finset.sum_map_toList, Finset.sum_map_toList] at key
  have h0 : 0 ≤ ∑ i, |f i| := Finset.sum_nonneg fun i _ => abs_nonneg (f i)
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1024 / 1023)) h0
  have h3 : 0 ≤ (n : ℝ) * η := by positivity
  have h4 := (abs_le.1 key).2
  linarith

/-- One neuron: its line below the row, and the sizes of its products. -/
private theorem aux_neuron {lam al ol ah oh a o z y : ℝ} (hal : |al| ≤ a) (hah : |ah| ≤ a)
    (hol : |ol| ≤ o) (hoh : |oh| ≤ o) {r : ℝ}
    (hy : al * z + ol - r ≤ y ∧ y ≤ ah * z + oh + r) : -- --- CONCL ---
    (max lam 0 * al + min lam 0 * ah) * z + max lam 0 * ol + min lam 0 * oh ≤ lam * y + |lam| * r
      ∧ |max lam 0 * al| + |min lam 0 * ah| ≤ |lam| * a
      ∧ |max lam 0 * ol| + |min lam 0 * oh| ≤ |lam| * o := by -- --- PROOF ---
  rcases le_total 0 lam with h | h
  · rw [max_eq_left h, min_eq_right h]
    nth_rewrite 1 [abs_of_nonneg h]
    have h1 := mul_le_mul_of_nonneg_left hy.1 h
    have h2 := mul_le_mul_of_nonneg_left hal (abs_nonneg lam)
    have h3 := mul_le_mul_of_nonneg_left hol (abs_nonneg lam)
    simp only [abs_mul, abs_zero, zero_mul, add_zero]
    exact ⟨by linarith, h2, h3⟩
  · rw [max_eq_right h, min_eq_left h]
    nth_rewrite 1 [abs_of_nonpos h]
    have h1 := mul_le_mul_of_nonpos_left hy.2 h
    have h2 := mul_le_mul_of_nonneg_left hah (abs_nonneg lam)
    have h3 := mul_le_mul_of_nonneg_left hoh (abs_nonneg lam)
    simp only [abs_mul, abs_zero, zero_mul, zero_add, add_zero]
    exact ⟨by linarith, h2, h3⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardBackwardActivation_le {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {n : ℕ}
    (hn : ((n : ℝ) + 2) * u ≤ 1 / 1024) {lam μ al ol ah oh a o m E F : Fin n → ℝ}
    (hal : ∀ i, |al i| ≤ a i) (hah : ∀ i, |ah i| ≤ a i) (hol : ∀ i, |ol i| ≤ o i)
    (hoh : ∀ i, |oh i| ≤ o i)
    (hE : ∀ i, 1024 / 1023 * ((n + 2) * u) * (a i * m i + o i) + 2 * (u * o i + η) ≤ E i)
    (hF : ∀ i, 1024 / 1023 * ((n + 2) * u) * m i ≤ F i) {s : Fin n → SumTree (Fin 3)}
    {sl sh : SumTree (Fin n)}
    (hs : ∀ i, (s i).leaves.Perm [0, 1, 2] ∨ (s i).leaves.Perm [0, 1] ∧ μ i = 0)
    (hsl : sl.leaves.Perm Finset.univ.toList) (hsh : sh.leaves.Perm Finset.univ.toList)
    {lam' : Fin n → ℝ} {cl ch : ℝ}
    (hlam : ∀ i, (s i).IsComputed u η ![max (lam i) 0 * al i, min (lam i) 0 * ah i, μ i] (lam' i))
    (hcl : sl.IsComputed u η (fun i => max (lam i) 0 * ol i) cl)
    (hch : sh.IsComputed u η (fun i => min (lam i) 0 * oh i) ch) {z y : Fin n → ℝ}
    (hz : ∀ i, |z i| ≤ m i) (hy : ∀ i, al i * z i + ol i - 2 * (u * o i + η) ≤ y i
      ∧ y i ≤ ah i * z i + oh i + 2 * (u * o i + η)) : -- --- CONCL ---
    ((∑ i, lam' i * z i) + cl + ch)
        - ((∑ i, |lam i| * E i) + (∑ i, |μ i| * F i) + 4 * (n + 4) * η * (∑ i, m i)
          + 4 * (n + 4) * n * η)
      ≤ (∑ i, lam i * y i) + ∑ i, μ i * z i := by -- --- PROOF ---
  have hn1 : 1 ≤ n := by
    have := hsl.length_eq
    simp only [Finset.length_toList, Finset.card_univ, Fintype.card_fin] at this
    exact this ▸ sl.one_le_length_leaves
  have h1 := aux_constant hu hη hn1 hn hsl hcl
  have h2 := aux_constant hu hη hn1 hn hsh hch
  -- neuron by neuron: the coefficient, the line and the shares of the constants
  have h3 : ∀ i, lam' i * z i + max (lam i) 0 * ol i + min (lam i) 0 * oh i
      + 1024 / 1023 * ((n + 2) * u) * |max (lam i) 0 * ol i|
      + 1024 / 1023 * ((n + 2) * u) * |min (lam i) 0 * oh i|
      ≤ lam i * y i + μ i * z i + |lam i| * E i + |μ i| * F i + 6 * η * m i := fun i => by
    have c1 := (abs_le.1 (aux_coefficient hu hη hn1 hn (hs i) (hlam i) (hz i))).2
    obtain ⟨c2, c3, c4⟩ := aux_neuron (lam := lam i) (hal i) (hah i) (hol i) (hoh i) (hy i)
    have hm := (abs_nonneg _).trans (hz i)
    have hg : 0 ≤ 1024 / 1023 * (((n : ℝ) + 2) * u) := by positivity
    have c5 := mul_le_mul_of_nonneg_left c3 (mul_nonneg hg hm)
    have c6 := mul_le_mul_of_nonneg_left c4 hg
    have c7 := mul_le_mul_of_nonneg_left (hE i) (abs_nonneg (lam i))
    have c8 := mul_le_mul_of_nonneg_left (hF i) (abs_nonneg (μ i))
    linarith
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
  -- what is lost by flushes to zero
  have hm : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (abs_nonneg _).trans (hz i)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h5 := mul_le_mul_of_nonneg_right n1 (mul_nonneg hη hm)
  have h6 := mul_le_mul_of_nonneg_right n1 (by positivity : 0 ≤ (n : ℝ) * η)
  linarith [mul_nonneg hη hm, (by positivity : 0 ≤ (n : ℝ) * η)]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
