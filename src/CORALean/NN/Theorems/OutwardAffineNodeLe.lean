module

public import CORALean.Global.Float.IsComputedSum
public import CORALean.Global.Float.SumTreeErrorUniv

@[expose] public section

/-!
# The computed bound of a node of the search on affine forms is a lower bound

A node puts `D` neurons on a side each, with multipliers `p, q ≥ 0` for the sides and the root's
bounds. The bound is the Lagrangian's minimum over the box of the factors, computed to nearest in
any order and lowered by `aux_node_rounding`. It is at most the row.

A difference or sum of sizes that is multiplied afterwards (`p - q`, `l - c`, `c - u`,
`|r| + p + q`, `|c| + w`, `|b| + |A|₁`, `|A|₁`) has its relative error only: gradual underflow keeps
it exact.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `c₀` – center of the row less its offset
* `w₀` – distance of the row below its form
* `Y` – value of the row less its offset
* `v` – computed value before the raise is taken off
* `M` – computed sum of the sizes
* `aw` – computed sum of the neurons' distances
* `av` – computed sum of it and the row's distance
* `e₀` – computed error of the sums
* `g` – computed sum of the distances and the error
* `e₁` – computed error of this addition
* `loss` – computed raise
* `res` – computed bound of the node
* `n` – number of factors
* `D` – number of split neurons
* `d` – coefficients of the row
* `e` – factors
* `t` – computed entries
* `hot` – the own factor of each split neuron
* `A` – rows of the neurons' inputs
* `c` – centers of the neurons' inputs
* `w` – distances of the neurons' inputs from their forms
* `δ` – what the neurons' inputs miss their forms by
* `sg` – signs of the sides
* `β₀` – offsets of the sides
* `β₁` – exact offsets of the root's bounds
* `p` – multipliers of the sides
* `q` – multipliers of the root's bounds
* `ρ` – exact coefficients of the neurons' inputs after the substitution
* `σ` – exact shifts of the constant
* `r` – computed coefficients
* `s` – computed shifts
* `pm` – computed `p - q`
* `b` – computed offsets of the root's bounds
* `B₀` – computed `|β₀| + a`
* `B₁` – computed `|b| + a`
* `cw` – computed `|c| + w`
* `μ` – computed `p + q`
* `τ` – computed `|r| + μ`
* `a` – computed 1-norms of the neurons' rows

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hk` – there are few enough factors and neurons for the formula
* `hnD` – the product of their numbers is small against `1 / u`
* `hinj` – the neurons have their own factors
* `hw₀` – the row's distance is not negative
* `he` – the factors are in `[-1, 1]`
* `hδ` – the neurons' inputs are within their distances of their forms
* `hsg` – a sign is at most 1
* `hp` – the multipliers of the sides are not negative
* `hq` – the multipliers of the root's bounds are not negative
* `h₀` – the factors are on the sides
* `h₁` – and within the root's bounds
* `hrow` – the row is at least its form less its distance
* `hsubst` – a neuron's own term is the substituted one
* `hsub` – the computed substitution misses the exact one by a few roundings
  (`outwardSubstitution_holds`)
* `hpm` – `p - q` is rounded, without underflow
* `hb` – `b` is rounded, without underflow
* `ht` – the entries are computed
* `hv` – the value is computed
* `ha` – the 1-norms are computed, without underflow
* `hB₀` – `B₀` is rounded, without underflow
* `hB₁` – `B₁` is rounded, without underflow
* `hcw` – `cw` is rounded, without underflow
* `hμ` – `μ` is rounded, without underflow
* `hτ` – `τ` is rounded, without underflow
* `hM` – the sizes are computed
* `haw` – the neurons' distances are summed
* `hav` – the row's distance is added
* `he₀` – `e₀` is `2 (2 n + 2 D + 36) u M + 4 (n + 4) (D + 1) η`, up to its own rounding and a flush
* `hg` – `g` is rounded
* `he₁` – `e₁` is `2 (D + 8) u g + 4 (D + 4) η`, up to its own rounding and a flush to zero
* `hloss` – `loss` is rounded
* `hres` – `res` is rounded

## Conclusion
* the computed bound is at most the row less its offset
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A row splits into the neurons' own factors and the rest. -/
private theorem aux_split {n D : ℕ} {d d' : Fin n → ℝ} {hot : Fin D → Fin n}
    (hinj : Function.Injective hot) (hown : ∀ j, d' (hot j) = 0)
    (hrest : ∀ l, (∀ j, hot j ≠ l) → d' l = d l) (f : Fin n → ℝ) : -- --- CONCL ---
    ∑ l, d l * f l = (∑ l, d' l * f l) + ∑ j, d (hot j) * f (hot j) := by -- --- PROOF ---
  have h : ∑ l, (d l - d' l) * f l = ∑ l ∈ Finset.univ.image hot, (d l - d' l) * f l := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_).symm
    rw [hrest l fun j hj => hl (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩), sub_self, zero_mul]
  rw [Finset.sum_image hinj.injOn] at h
  simp only [hown, sub_zero] at h
  simp only [sub_mul, Finset.sum_sub_distrib] at h
  linarith only [h]

/-- The own coefficients and the rest are at most all of the row. -/
private theorem aux_split_abs {n D : ℕ} {d d' : Fin n → ℝ} {hot : Fin D → Fin n}
    (hinj : Function.Injective hot) (hown : ∀ j, d' (hot j) = 0)
    (hrest : ∀ l, (∀ j, hot j ≠ l) → d' l = d l) : -- --- CONCL ---
    (∑ l, |d' l|) ≤ ∑ l, |d l| ∧ ∑ j, |d (hot j)| ≤ ∑ l, |d l| := by -- --- PROOF ---
  constructor
  · refine Finset.sum_le_sum fun l _ => ?_
    by_cases h : ∃ j, hot j = l
    · obtain ⟨j, rfl⟩ := h
      rw [hown, abs_zero]
      exact abs_nonneg _
    · rw [hrest l fun j hj => h ⟨j, hj⟩]
  · rw [← Finset.sum_image (f := fun l => |d l|) hinj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _

/-- One split neuron's term with its two constraints. -/
private theorem aux_neuron {sg β₀ β₁ p q ρ σ r s z' a w δ S e : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsg : |sg| ≤ 1) (h₀ : β₀ + sg * z' ≤ 0) (h₁ : β₁ - sg * z' ≤ 0) (hS : |S| ≤ a)
    (hz : z' = S + δ) (hδ : |δ| ≤ w) (he : e = ρ * z' + σ) : -- --- CONCL ---
    s + (p * β₀ + q * β₁) + (r * S + sg * (p - q) * S) - (|r| + p + q) * w
      - (|r - ρ| * (a + w) + |s - σ|) ≤ e := by -- --- PROOF ---
  have hz' : |z'| ≤ a + w := by rw [hz]; exact (abs_add_le _ _).trans (add_le_add hS hδ)
  have c0 := mul_nonpos_of_nonneg_of_nonpos hp h₀
  have c1 := mul_nonpos_of_nonneg_of_nonpos hq h₁
  have e1 : |(r - ρ) * z'| ≤ |r - ρ| * (a + w) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz' (abs_nonneg _)
  have c : |r + sg * (p - q)| ≤ |r| + p + q := by
    refine (abs_add_le _ _).trans ?_
    have h1 : |sg * (p - q)| ≤ |p - q| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hsg
    have h2 : |p - q| ≤ p + q := abs_le.2 ⟨by linarith only [hp], by linarith only [hq]⟩
    linarith only [h1, h2]
  have e2 : |(r + sg * (p - q)) * δ| ≤ (|r| + p + q) * w := by
    rw [abs_mul]
    exact mul_le_mul c hδ (abs_nonneg _) (by positivity)
  have f1 := (abs_le.1 e1).2
  have f2 := (abs_le.1 e2).1
  have f3 := (abs_le.1 (le_refl |s - σ|)).2
  subst hz he
  linarith only [c0, c1, f1, f2, f3]

/-- Weak duality at the computed substitution, with what it misses. -/
private theorem aux_duality {n D : ℕ} {c₀ w₀ Y : ℝ} {d d' e : Fin n → ℝ} {hot : Fin D → Fin n}
    (hinj : Function.Injective hot) (hown : ∀ j, d' (hot j) = 0)
    (hrest : ∀ l, (∀ j, hot j ≠ l) → d' l = d l) {A : Fin D → Fin n → ℝ}
    {w δ sg β₀ β₁ p q ρ σ r s : Fin D → ℝ} (he : ∀ l, |e l| ≤ 1) (hδ : ∀ j, |δ j| ≤ w j)
    (hsg : ∀ j, |sg j| ≤ 1) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (h₀ : ∀ j, β₀ j + sg j * ((∑ l, A j l * e l) + δ j) ≤ 0)
    (h₁ : ∀ j, β₁ j - sg j * ((∑ l, A j l * e l) + δ j) ≤ 0)
    (hrow : c₀ - w₀ + ∑ l, d l * e l ≤ Y)
    (hsubst : ∀ j, d (hot j) * e (hot j) = ρ j *
    ((∑ l, A j l * e l) + δ j) + σ j) : -- --- CONCL ---
    c₀ + (∑ j, s j) + (∑ j, (p j * β₀ j + q j * β₁ j))
      - (∑ l, |d' l + (∑ j, r j * A j l) + ∑ j, sg j * (p j - q j) * A j l|)
      - (∑ j, (|r j| + p j + q j) * w j) - w₀
      - ∑ j, (|r j - ρ j| * ((∑ l, |A j l|) + w j) + |s j - σ j|) ≤ Y := by -- --- PROOF ---
  have hS : ∀ j, |∑ l, A j l * e l| ≤ ∑ l, |A j l| := fun j => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (he l)
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => aux_neuron (s := s j) (r := r j)
    (hp j) (hq j) (hsg j) (h₀ j) (h₁ j) (hS j) rfl (hδ j) (hsubst j)
  -- the terms of the neurons, together
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib] at h2
  have h3 : -(∑ l, |d' l + (∑ j, r j * A j l) + ∑ j, sg j * (p j - q j) * A j l|)
      ≤ ∑ l, (d' l + (∑ j, r j * A j l) + ∑ j, sg j * (p j - q j) * A j l) * e l := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have h4 := (abs_mul (d' l + (∑ j, r j * A j l) + ∑ j, sg j * (p j - q j) * A j l)
      (e l)).le.trans (mul_le_of_le_one_right (abs_nonneg _) (he l))
    linarith only [(abs_le.1 h4).1]
  -- the sum over the factors, taken apart by its parts
  have h5 : ∑ l, (d' l + (∑ j, r j * A j l) + ∑ j, sg j * (p j - q j) * A j l) * e l
      = (∑ l, d' l * e l) + ∑ j, (r j * (∑ l, A j l * e l)
        + sg j * (p j - q j) * (∑ l, A j l * e l)) := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc,
      add_assoc]
    congr 1
    exact congrArg₂ _ Finset.sum_comm Finset.sum_comm
  have h6 := aux_split hinj hown hrest e
  linarith only [h2, h3, h5, h6, hrow]

/-- One entry: a term and two terms per split neuron, the last ones with a rounded factor. -/
private theorem aux_entry {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {D : ℕ}
    (hk : (2 * (D : ℝ) + 1) * u ≤ 1 / 1024) (hD : 16 * ((D : ℝ) + 1) ^ 2 * u ≤ 1) {x t : ℝ}
    {y z : Fin D → ℝ} {st : SumTree (Option (Fin D ⊕ Fin D))}
    (hst : st.leaves.Perm Finset.univ.toList)
    (ht : st.IsComputed u η (fun k => k.elim x (Sum.elim y z)) t) : -- --- CONCL ---
    |t - (x + (∑ j, y j) + ∑ j, z j)|
      ≤ 1024 / 1023 * ((2 * D + 1) * u) * (|x| + (∑ j, |y j|) + ∑ j, |z j|)
      + (4 * D + 8 / 5) * η := by -- --- PROOF ---
  have key := SumTree.abs_computed_sub_le hu hη ht
  have hl : st.leaves.length = 2 * D + 1 := by
    rw [hst.length_eq, Finset.length_toList, Finset.card_univ]
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]; omega
  rw [(hst.map _).sum_eq, (hst.map _).sum_eq, Finset.sum_map_toList, Finset.sum_map_toList,
    hl] at key
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Option.elim, Sum.elim_inl,
    Sum.elim_inr, ← add_assoc] at key
  push_cast at key
  have g := one_add_pow_le hu (j := 2 * D + 1) (by push_cast; exact hk)
  push_cast at g
  have S0 : 0 ≤ |x| + (∑ j, |y j|) + ∑ j, |z j| := by positivity
  have k1 := mul_le_mul_of_nonneg_right (sub_le_sub_right g 1) S0
  rw [add_sub_cancel_left] at k1
  -- the absolute errors grow by less than half a unit
  have D0 := Nat.cast_nonneg (α := ℝ) D
  have small : (4 * (D : ℝ) + 1) * ((1 + u) ^ (2 * D + 1)) ≤ 4 * D + 8 / 5 := by
    have m := mul_le_mul_of_nonneg_left g (by linarith only [D0] : 0 ≤ 4 * (D : ℝ) + 1)
    have s : (4 * (D : ℝ) + 1) * ((2 * D + 1) * u) ≤ 1 / 2 := by
      have := mul_nonneg (by positivity : 0 ≤ 10 * (D : ℝ) + 7) hu
      linarith only [this, hD]
    linarith only [m, s]
  have k2 := mul_le_mul_of_nonneg_right small hη
  have e : (2 * (2 * (D : ℝ) + 1) - 1) = 4 * D + 1 := by ring
  rw [e] at key
  linarith only [key, k1, k2]

/-- The sum of the magnitudes of the entries. -/
private theorem aux_entries {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {n D : ℕ}
    (hk : (2 * (D : ℝ) + 1) * u ≤ 1 / 1024) (hD : 16 * ((D : ℝ) + 1) ^ 2 * u ≤ 1)
    {d' t : Fin n → ℝ} {A : Fin D → Fin n → ℝ} {sg p q r pm : Fin D → ℝ} {W : ℝ}
    (hW : ∑ l, |d' l| ≤ W) (hsg : ∀ j, |sg j| ≤ 1) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (hpm : ∀ j, |pm j - (p j - q j)| ≤ u * |p j - q j|)
    {st : Fin n → SumTree (Option (Fin D ⊕ Fin D))}
    (hst : ∀ l, (st l).leaves.Perm Finset.univ.toList)
    (ht : ∀ l, (st l).IsComputed u η (fun k => k.elim (d' l)
      (Sum.elim (fun j => r j * A j l) fun j => sg j * pm j * A j l)) (t l)) : -- --- CONCL ---
    |(∑ l, |t l|) - (∑ l, |d' l + (∑ j, r j * A j l) + ∑ j, sg j * (p j - q j) * A j l|)|
      ≤ (101 / 100 * (2 * D + 1) + 1) * (u * (W + (∑ j, |r j| * ∑ l, |A j l|)
      + ∑ j, (p j + q j) * ∑ l, |A j l|)) + n * ((4 * D + 8 / 5) * η) ∧
      ∑ l, |d' l + (∑ j, r j * A j l) + ∑ j, sg j * (p j - q j) * A j l|
      ≤ W + (∑ j, |r j| * ∑ l, |A j l|) + ∑ j, (p j + q j) * ∑ l, |A j l| := by -- --- PROOF ---
  have D0 := Nat.cast_nonneg (α := ℝ) D
  have u0 : u ≤ 1 / 1024 := by
    linarith only [hk, mul_nonneg D0 hu]
  -- the exact factors and the computed ones
  have pq : ∀ j, |p j - q j| ≤ p j + q j := fun j =>
    abs_le.2 ⟨by linarith only [hp j], by linarith only [hq j]⟩
  have m1 : ∀ j l, |sg j * (p j - q j) * A j l| ≤ (p j + q j) * |A j l| := fun j l => by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) (hsg j)).trans (pq j))
      (abs_nonneg _)
  have m2 : ∀ j l, |sg j * pm j * A j l - sg j * (p j - q j) * A j l|
      ≤ u * ((p j + q j) * |A j l|) := fun j l => by
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (mul_le_of_le_one_left (abs_nonneg _) (hsg j)).trans ((hpm j).trans ?_)
    exact mul_le_mul_of_nonneg_left (pq j) hu
  have m3 : ∀ j l, |sg j * pm j * A j l| ≤ (1 + u) * ((p j + q j) * |A j l|) := fun j l => by
    have h := abs_sub_abs_le_abs_sub (sg j * pm j * A j l) (sg j * (p j - q j) * A j l)
    linarith only [h, m1 j l, m2 j l]
  have S : ∀ f : Fin D → ℝ, ∑ l, ∑ j, f j * |A j l| = ∑ j, f j * ∑ l, |A j l| := fun f => by
    rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  -- every entry
  have h1 : ∀ l, |t l - (d' l + (∑ j, r j * A j l) + ∑ j, sg j * (p j - q j) * A j l)|
      ≤ 1024 / 1023 * ((2 * D + 1) * u) * (1 + u)
          * (|d' l| + (∑ j, |r j| * |A j l|) + ∑ j, (p j + q j) * |A j l|)
        + u * (∑ j, (p j + q j) * |A j l|) + (4 * D + 8 / 5) * η := by
    intro l
    have key := aux_entry hu hη hk hD (hst l) (ht l)
    have a : ∑ j, |r j * A j l| = ∑ j, |r j| * |A j l| :=
      Finset.sum_congr rfl fun j _ => abs_mul _ _
    have b : ∑ j, |sg j * pm j * A j l| ≤ (1 + u) * ∑ j, (p j + q j) * |A j l| := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => m3 j l
    have c : |(∑ j, sg j * pm j * A j l) - ∑ j, sg j * (p j - q j) * A j l|
        ≤ u * ∑ j, (p j + q j) * |A j l| := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => m2 j l)
    have R0 : 0 ≤ ∑ j, |r j| * |A j l| := by positivity
    -- the three parts of the entry's sizes, grown by one factor
    have grow : |d' l| + (∑ j, |r j * A j l|) + ∑ j, |sg j * pm j * A j l|
        ≤ (1 + u) * (|d' l| + (∑ j, |r j| * |A j l|) + ∑ j, (p j + q j) * |A j l|) := by
      rw [a]
      linarith only [b, mul_nonneg hu (add_nonneg (abs_nonneg (d' l)) R0)]
    have k := mul_le_mul_of_nonneg_left grow
      (show 0 ≤ 1024 / 1023 * ((2 * D + 1) * u) by positivity)
    rw [← mul_assoc _ (1 + u)] at k
    have tri := abs_sub_le (t l) (d' l + (∑ j, r j * A j l) + ∑ j, sg j * pm j * A j l)
      (d' l + (∑ j, r j * A j l) + ∑ j, sg j * (p j - q j) * A j l)
    rw [add_sub_add_left_eq_sub] at tri
    linarith only [tri, key, k, c]
  -- the magnitudes of the exact entries
  have h2 : ∑ l, |d' l + (∑ j, r j * A j l) + ∑ j, sg j * (p j - q j) * A j l|
      ≤ W + (∑ j, |r j| * ∑ l, |A j l|) + ∑ j, (p j + q j) * ∑ l, |A j l| := by
    have h : ∀ l, |d' l + (∑ j, r j * A j l) + ∑ j, sg j * (p j - q j) * A j l|
        ≤ |d' l| + (∑ j, |r j| * |A j l|) + ∑ j, (p j + q j) * |A j l| := fun l => by
      refine (abs_add_three _ _ _).trans (add_le_add (add_le_add le_rfl ?_) ?_)
      · exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => (abs_mul _ _).le)
      · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => m1 j l)
    refine (Finset.sum_le_sum fun l _ => h l).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, S fun j => |r j|, S fun j => p j + q j]
    exact add_le_add (add_le_add hW le_rfl) le_rfl
  refine ⟨?_, h2⟩
  -- the errors of the entries, over all factors
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun l _ => (abs_abs_sub_abs_le_abs_sub _ _).trans (h1 l)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_add_distrib, S fun j => |r j|, S fun j => p j + q j,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have P0 : 0 ≤ ∑ j, (p j + q j) * ∑ l, |A j l| := Finset.sum_nonneg fun j _ =>
    mul_nonneg (add_nonneg (hp j) (hq j)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have R0 : 0 ≤ ∑ j, |r j| * ∑ l, |A j l| := by positivity
  have W0 : 0 ≤ W := le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW
  -- the factor of the entries' error, in one unit of `u`
  have c0 : 0 ≤ 1024 / 1023 * ((2 * (D : ℝ) + 1) * u) * (1 + u) := by positivity
  have c1 : 1024 / 1023 * ((2 * (D : ℝ) + 1) * u) * (1 + u) ≤ 101 / 100 * (2 * D + 1) * u := by
    have a := mul_le_mul_of_nonneg_left (by linarith only [u0] : 1 + u ≤ 1025 / 1024)
      (show 0 ≤ 1024 / 1023 * ((2 * (D : ℝ) + 1) * u) by positivity)
    have b := mul_nonneg (by positivity : 0 ≤ 2 * (D : ℝ) + 1) hu
    linarith only [a, b]
  have m := mul_le_mul c1 (add_le_add (add_le_add hW le_rfl) le_rfl)
    (show 0 ≤ (∑ l, |d' l|) + (∑ j, |r j| * ∑ l, |A j l|)
      + ∑ j, (p j + q j) * ∑ l, |A j l| by positivity) (le_trans c0 c1)
  have n1 := mul_le_mul_of_nonneg_left (show (∑ j, (p j + q j) * ∑ l, |A j l|)
    ≤ W + (∑ j, |r j| * ∑ l, |A j l|) + ∑ j, (p j + q j) * ∑ l, |A j l| by
      linarith only [W0, R0]) hu
  linarith only [m, n1]

/-- The error of the final sum, in the sizes of the terms. -/
private theorem aux_value {u η N D X S₀ R B F G G' T T' v : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hN : 0 ≤ N) (hD : 0 ≤ D) (hk : (2 * N + 2 * D + 36) * u ≤ 1 / 1024) (hDN : D ≤ N)
    (hnD : 16 * (N + 3 * D + 1) * (D + 1) * u ≤ 1) (hS : 0 ≤ S₀) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hX : X = S₀ + R + B) (hT' : T' ≤ R)
    (hT : |T - T'| ≤ (101 / 100 * (2 * D + 1) + 1) * (u * R) + N * ((4 * D + 8 / 5) * η))
    (hG : |G - G'| ≤ u * B) {Q : ℝ} (hQ : Q ≤ (1 + u) * B)
    (hv : |v - (F + G - T)| ≤ 1024 / 1023 * ((N + 3 * D + 1) * u) * (S₀ + Q + T)
      + 1024 / 1023 * (2 * (N + 3 * D + 1) - 1) * η) : -- --- CONCL ---
    |v - (F + G' - T')| ≤ (11 / 10 * N + 26 / 5 * D + 5) * (u * X)
      + (4 * N * D + 39 / 10 * N + 61 / 10 * D + 2) * η := by -- --- PROOF ---
  have X0 : 0 ≤ X := by linarith only [hX, hS, hR, hB]
  have uX := mul_nonneg hu X0
  have uR := mul_le_mul_of_nonneg_left (show R ≤ X by linarith only [hX, hS, hB]) hu
  have uB := mul_le_mul_of_nonneg_left (show B ≤ X by linarith only [hX, hS, hR]) hu
  obtain ⟨H, hH⟩ : ∃ H, H = N * ((4 * D + 8 / 5) * η) := ⟨_, rfl⟩
  rw [← hH] at hT
  have H0 : 0 ≤ H := hH ▸ mul_nonneg hN (mul_nonneg (by linarith only [hD]) hη)
  obtain ⟨k, hkk⟩ : ∃ k, k = N + 3 * D + 1 := ⟨_, rfl⟩
  rw [← hkk] at hv hnD
  have k0 : 0 ≤ k := by linarith only [hkk, hN, hD]
  have ku : k * u ≤ 1 / 1024 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hu) hk
    linarith only [hkk, hN, hDN]
  -- the sizes of the terms
  have c : (101 / 100 * (2 * D + 1) + 1) * u ≤ 1 / 256 := by
    have := mul_nonneg (add_nonneg hN hD) hu
    linarith only [hk, this, hu, mul_nonneg hD hu, mul_nonneg hN hu]
  have cR := mul_le_mul_of_nonneg_right c hR
  have u1 : u ≤ 1 / 1024 := by
    linarith only [hk, hu, mul_nonneg hN hu, mul_nonneg hD hu]
  have u1B := mul_le_mul_of_nonneg_right u1 hB
  have Z : S₀ + Q + T ≤ 101 / 100 * X + H := by
    linarith only [(abs_le.1 hT).2, hT', hQ, cR, u1B, hX, hS, hR, hB]
  have z := mul_le_mul_of_nonneg_left Z (show 0 ≤ 1024 / 1023 * (k * u) from
    mul_nonneg (by norm_num) (mul_nonneg k0 hu))
  -- the absolute errors of the entries, grown by the final sum
  have grow : k * u * H ≤ N * η / 4 := by
    have a : k * u * (4 * D + 8 / 5) ≤ 1 / 4 := by
      have := mul_nonneg (mul_nonneg k0 hu) (show 0 ≤ 12 / 5 by norm_num)
      linarith only [hnD, this]
    have b := mul_le_mul_of_nonneg_right a (mul_nonneg hN hη)
    rw [hH]
    linarith only [b]
  have kX : 0 ≤ k * (u * X) := mul_nonneg k0 uX
  have G0 := abs_le.1 hG
  have T0 := abs_le.1 hT
  have v0 := abs_le.1 hv
  have Nη := mul_nonneg hN hη
  have Dη := mul_nonneg hD hη
  have rel : (101 / 100 * (2 * D + 1) + 1) * (u * R)
      ≤ (101 / 100 * (2 * D + 1) + 1) * (u * X) :=
    mul_le_mul_of_nonneg_left uR (by linarith only [hD])
  -- the final sum's terms, in one unit
  have DuX := mul_nonneg hD uX
  have NuX := mul_nonneg hN uX
  have kk : k * (u * X) = N * (u * X) + 3 * (D * (u * X)) + u * X := by rw [hkk]; ring
  have zk : 1024 / 1023 * (k * u) * (101 / 100 * X + H)
      ≤ 103 / 100 * (k * (u * X)) + 1024 / 1023 * (N * η / 4) := by
    linarith only [grow, kX]
  have hk2 : 1024 / 1023 * (2 * k - 1) * η
      = 1024 / 1023 * (2 * (N * η) + 6 * (D * η) + η) := by rw [hkk]; ring
  have Hv : H = 4 * (N * D * η) + 8 / 5 * (N * η) := by rw [hH]; ring
  have NDη : 0 ≤ N * D * η := mul_nonneg (mul_nonneg hN hD) hη
  refine abs_le.2 ⟨?_, ?_⟩
  -- both sides of the error
  · linarith only [v0.1, G0.1, T0.2, T0.1, z, zk, hk2, Hv, rel, uB, kk, DuX, NuX, uX, Nη, Dη, hη,
      NDη]
  · linarith only [v0.2, G0.2, T0.2, T0.1, z, zk, hk2, Hv, rel, uB, kk, DuX, NuX, uX, Nη, Dη, hη,
      NDη]

/-- A computed sum of sizes is hardly below the exact one. -/
private theorem aux_tree {ι : Type} [Fintype ι] {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {s : SumTree ι} (hs : s.leaves.Perm Finset.univ.toList)
    {v : ℝ} (h : s.IsComputed u η x v) {m : ℕ} (hm : (m : ℝ) * u ≤ 1 / 1024)
    (hc : Fintype.card ι ≤ 2 * m) : -- --- CONCL ---
    255 / 256 * (∑ i, x i) - 3 * Fintype.card ι * η ≤ v := by -- --- PROOF ---
  have key := SumTree.abs_computed_sub_le hu hη h
  have hl : s.leaves.length = Fintype.card ι := by rw [hs.length_eq, Finset.length_toList]; rfl
  simp only [(hs.map _).sum_eq, Finset.sum_map_toList, abs_of_nonneg (hx _), hl] at key
  have g := one_add_pow_le hu hm
  have p : (1 + u) ^ Fintype.card ι ≤ 1 + 1 / 256 := by
    refine (pow_le_pow_right₀ (by linarith only [hu]) hc).trans ?_
    rw [two_mul, pow_add]
    have g1 : (1 + u) ^ m ≤ 1 + 1 / 1023 := by linarith only [g, hm]
    have g0 : 0 ≤ (1 + u) ^ m := by positivity
    exact (mul_le_mul g1 g1 g0 (by norm_num)).trans (by norm_num)
  -- the relative error against the sum
  have S0 : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  have k1 := mul_le_mul_of_nonneg_right (show (1 + u) ^ Fintype.card ι - 1 ≤ 1 / 256 by
    linarith only [p]) S0
  have c1 : (1 : ℝ) ≤ Fintype.card ι := by
    have := s.one_le_length_leaves
    rw [hl] at this
    exact_mod_cast this
  have k2 := mul_le_mul_of_nonneg_left p
    (mul_nonneg (by linarith only [c1] : 0 ≤ 2 * (Fintype.card ι : ℝ) - 1) hη)
  have cη := mul_le_mul_of_nonneg_right c1 hη
  linarith only [(abs_le.1 key).1, k1, k2, cη, hη]

/-- A rounded sum of sizes from below. -/
private theorem aux_low {u x v : ℝ} (h : |v - x| ≤ u * x) : (1 - u) * x ≤ v := by
  linarith only [(abs_le.1 h).1]

/-- The computed sizes of one split neuron are hardly below the exact ones. -/
private theorem aux_terms {u p q r β₀ β₁ b c w a P B₀ B₁ cw μ τ : ℝ} (hu : 0 ≤ u)
    (u0 : u ≤ 1 / 4096) (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : 0 ≤ w) (hP : 0 ≤ P)
    (ha : 1022 / 1023 * P ≤ a) (hb : |b - β₁| ≤ u * |β₁|)
    (hB₀ : |B₀ - (|β₀| + a)| ≤ u * (|β₀| + a)) (hB₁ : |B₁ - (|b| + a)| ≤ u * (|b| + a))
    (hcw : |cw - (|c| + w)| ≤ u * (|c| + w)) (hμ : |μ - (p + q)| ≤ u * (p + q))
    (hτ : |τ - (|r| + μ)| ≤ u * (|r| + μ)) : -- --- CONCL ---
    99 / 100 * (|r| * P) ≤ |r| * a ∧ 99 / 100 * (p * (|β₀| + P)) ≤ p * B₀ ∧
      99 / 100 * (q * (|β₁| + P)) ≤ q * B₁ ∧
      99 / 100 * ((|r| + p + q) * (|c| + w)) ≤ τ * cw ∧ 0 ≤ a ∧ 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ cw ∧
      0 ≤ τ ∧ (1 - 2 * u) * (|r| + p + q) ≤ τ := by -- --- PROOF ---
  have a0 : 0 ≤ a := le_trans (by positivity) ha
  have u1 : 0 ≤ 1 - u := by linarith only [u0]
  -- every rounded sum from below
  have l0 := aux_low hB₀
  have l1 := aux_low hB₁
  have lc := aux_low hcw
  have lμ := aux_low hμ
  have μ0 : 0 ≤ μ := le_trans (mul_nonneg u1 (add_nonneg hp hq)) lμ
  have lτ := aux_low hτ
  have lb : (1 - u) * |β₁| ≤ |b| := by
    have h := abs_sub_abs_le_abs_sub β₁ b
    rw [abs_sub_comm] at h
    linarith only [h, hb]
  -- against the exact sizes
  have f : ∀ x y : ℝ, 0 ≤ x → 1022 / 1023 * x ≤ y → 99 / 100 * x ≤ (1 - u) * y := by
    intro x y hx h
    have := mul_le_mul_of_nonneg_left h u1
    have := mul_le_mul_of_nonneg_right u0 hx
    linarith
  -- the offsets of the sides
  have e0 : 99 / 100 * (|β₀| + P) ≤ B₀ :=
    (f _ _ (by positivity) (by linarith only [ha, abs_nonneg β₀])).trans l0
  have e1 : 99 / 100 * (|β₁| + P) ≤ B₁ := by
    refine (f _ _ (by positivity) ?_).trans l1
    have := mul_le_mul_of_nonneg_right u0 (abs_nonneg β₁)
    linarith only [lb, this, ha, abs_nonneg β₁]
  have S0 : 0 ≤ |r| + p + q := by positivity
  have t : (1 - 2 * u) * (|r| + p + q) ≤ τ := by
    have h := mul_le_mul_of_nonneg_left (show (1 - u) * (|r| + p + q) ≤ |r| + μ by
      linarith only [lμ, mul_nonneg hu (abs_nonneg r)]) u1
    have := mul_nonneg (mul_nonneg hu hu) S0
    linarith only [h, lτ, this]
  -- the factors of the products
  have t' : 999 / 1000 * (|r| + p + q) ≤ τ := by
    have := mul_le_mul_of_nonneg_right u0 S0
    linarith only [t, this, S0]
  have c' : 999 / 1000 * (|c| + w) ≤ cw := by
    have := mul_le_mul_of_nonneg_right u0 (add_nonneg (abs_nonneg c) hw)
    linarith only [lc, this, abs_nonneg c, hw]
  have τ0 : 0 ≤ τ := le_trans (by positivity) t'
  have cw0 : 0 ≤ cw := le_trans (by positivity) c'
  -- the products, one side of the bound each
  refine ⟨?_, ?_, ?_, ?_, a0, le_trans (by positivity) e0, le_trans (by positivity) e1, cw0, τ0, t⟩
  · have := mul_le_mul_of_nonneg_left (show 99 / 100 * P ≤ a by linarith only [ha, hP])
      (abs_nonneg r)
    linarith only [this]
  · have := mul_le_mul_of_nonneg_left e0 hp
    linarith only [this]
  · have := mul_le_mul_of_nonneg_left e1 hq
    linarith only [this]
  · have := mul_le_mul t' c' (by positivity) τ0
    have := mul_nonneg S0 (add_nonneg (abs_nonneg c) hw)
    linarith

/-- The share of the distances is small. -/
private theorem aux_small {u D : ℝ} (hu : 0 ≤ u) (hD : 0 ≤ D) (hsmall : 16 * (D + 1) ^ 2 * u ≤ 1)
    (u0 : u ≤ 1 / 4096) : -- --- CONCL ---
    (3 / 2 * D + 4) * u ≤ 1 / 64 := by -- --- PROOF ---
  have D1 : 0 ≤ (D + 1) * u := mul_nonneg (by linarith only [hD]) hu
  have sq : ((D + 1) * u) ^ 2 ≤ (1 / 256) ^ 2 := by
    have := mul_le_mul hsmall u0 hu zero_le_one
    linarith
  have := (sq_le_sq₀ D1 (by norm_num)).1 sq
  linarith only [this, mul_nonneg hD hu, hu]

/-- The computed distances of the neurons and of the row. -/
private theorem aux_distance {u η D A w₀ aw av : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hD : 0 ≤ D) (u0 : u ≤ 1 / 4096) (Du : (3 / 2 * D + 4) * u ≤ 1 / 64) (hA : 0 ≤ A)
    (hw : 0 ≤ w₀) (haw : (1 - (3 / 2 * D + 2) * u) * A - 2 * D * η ≤ aw)
    (haw0 : -(2 * D * η) ≤ aw) (hav : |av - (aw + w₀)| ≤ u * |aw + w₀| + η) : -- --- CONCL ---
    (1 - (3 / 2 * D + 4) * u) * (A + w₀) - (2 * D + 2) * η ≤ av ∧ -((2 * D + 2) * η)
      ≤ av := by -- --- PROOF ---
  have Dη := mul_nonneg hD hη
  have uη := mul_le_mul_of_nonneg_right u0 hη
  have uDη := mul_le_mul_of_nonneg_right u0 Dη
  have uD : u * (D * η) ≤ 1 / 64 * η := by
    have := mul_le_mul_of_nonneg_right
      (show u * D ≤ 1 / 64 by linarith only [Du, hu, mul_nonneg hD hu]) hη
    linarith only [this]
  have h := abs_le.1 hav
  have X : (1 - (3 / 2 * D + 2) * u) * (A + w₀) - 2 * D * η ≤ aw + w₀ := by
    have := mul_nonneg (mul_nonneg (by linarith only [hD] : 0 ≤ 3 / 2 * D + 2) hu) hw
    linarith only [haw, this]
  have Y : -(2 * D * η) ≤ aw + w₀ := by linarith only [haw0, hw]
  have Aw := add_nonneg hA hw
  have uAw := mul_nonneg hu Aw
  have DuAw := mul_nonneg hD uAw
  -- both signs of the exact sum
  rcases abs_cases (aw + w₀) with ⟨e, hs⟩ | ⟨e, hs⟩ <;> rw [e] at h
  · have m := mul_le_mul_of_nonneg_left X (by linarith only [u0] : 0 ≤ 1 - u)
    have z := mul_nonneg hu hs
    have q := mul_nonneg (mul_nonneg (by linarith only [hD] : 0 ≤ 3 / 2 * D + 2) hu) uAw
    have uD := mul_nonneg hu Dη
    exact ⟨by linarith only [h.1, m, q, uD, hη, uAw],
      by linarith only [h.1, hs, z, Y, uDη, uη, hη, Dη,
        mul_le_mul_of_nonneg_right u0 hs]⟩
  · have k := mul_le_mul_of_nonneg_left Y (by linarith only [hu] : 0 ≤ 1 + u)
    have m := mul_le_mul_of_nonneg_right Du Aw
    have low : -((2 * D + 2) * η) ≤ av := by linarith only [h.1, k, uD, hη, Dη]
    refine ⟨?_, low⟩
    have av1 : (1 + u) * (aw + w₀) - η ≤ av := by linarith only [h.1]
    have k3 := mul_le_mul_of_nonneg_left X (by linarith only [hu] : 0 ≤ 1 + u)
    have q := mul_nonneg (show 0 ≤ 3 - (3 / 2 * D + 2) * u by linarith only [Du, hu]) uAw
    linarith only [av1, k3, q, uD, hη, Dη]

/-- The computed error of the sums added to the distance, and the raise of it. -/
private theorem aux_sum_loss {u η D av e₀ g e₁ loss : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hD : 0 ≤ D) (u0 : u ≤ 1 / 4096) (hav : -((2 * D + 2) * η) ≤ av) (he₀ : 9 * (D + 1) * η ≤ e₀)
    (hg : |g - (av + e₀)| ≤ u * |av + e₀| + η)
    (he₁ : 1023 / 1024 * (2 * (D + 8) * u * g + 4 * (D + 4) * η) - η ≤ e₁)
    (hloss : |loss - (g + e₁)| ≤ u * |g + e₁| + η) : -- --- CONCL ---
    0 ≤ av + e₀ ∧ (1 - u) * (av + e₀) - η ≤ g ∧ 0 ≤ g ∧
      (7 / 4 * D + 14) * (u * g) + (3 * D + 14) * η ≤ e₁ ∧ (1 - u) * (g + e₁) - η ≤ loss ∧
      0 ≤ loss := by -- --- PROOF ---
  have Dη := mul_nonneg hD hη
  have uη := mul_le_mul_of_nonneg_right u0 hη
  have s0 : 0 ≤ av + e₀ := by linarith only [hav, he₀, Dη, hη]
  rw [abs_of_nonneg s0] at hg
  have gl : (1 - u) * (av + e₀) - η ≤ g := by linarith only [(abs_le.1 hg).1]
  have g0 : 0 ≤ g := by
    have m := mul_le_mul_of_nonneg_left
      (show (7 * D + 7) * η ≤ av + e₀ by linarith only [hav, he₀, Dη, hη])
      (by linarith only [u0] : 0 ≤ 1 - u)
    have n := mul_le_mul_of_nonneg_right u0 (show 0 ≤ (7 * D + 7) * η by
      linarith only [Dη, hη])
    linarith only [gl, m, n, Dη, hη]
  -- the error of the sums
  have ug := mul_nonneg hu g0
  have Dug := mul_nonneg hD ug
  have e1 : (7 / 4 * D + 14) * (u * g) + (3 * D + 14) * η ≤ e₁ := by
    linarith only [he₁, ug, Dug, Dη, hη]
  have e10 : 0 ≤ e₁ := by
    have := mul_nonneg (by linarith only [hD] : 0 ≤ 7 / 4 * D + 14) ug
    linarith only [e1, this, Dη, hη]
  rw [abs_of_nonneg (add_nonneg g0 e10)] at hloss
  have l1 : (1 - u) * (g + e₁) - η ≤ loss := by linarith only [(abs_le.1 hloss).1]
  have loss0 : 0 ≤ loss := by
    have m := mul_le_mul_of_nonneg_left
      (show (3 * D + 14) * η ≤ g + e₁ by
        have := mul_nonneg (by linarith only [hD] : 0 ≤ 7 / 4 * D + 14) ug
        linarith only [g0, e1, this])
      (by linarith only [u0] : 0 ≤ 1 - u)
    have n := mul_le_mul_of_nonneg_right u0 (show 0 ≤ (3 * D + 14) * η by
      linarith only [Dη, hη])
    linarith only [l1, m, n, Dη, hη]
  exact ⟨s0, gl, g0, e1, l1, loss0⟩

/-- `(1 - u) loss` keeps the distances and the computed error. -/
private theorem aux_keep {u η D w av e₀ g e₁ loss : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hD : 0 ≤ D) (u0 : u ≤ 1 / 4096) (Du : (3 / 2 * D + 4) * u ≤ 1 / 64) (Aw : 0 ≤ w)
    (e00 : 0 ≤ e₀) (big : (1 - (3 / 2 * D + 4) * u) * w - (2 * D + 2) * η ≤ av)
    (s0 : 0 ≤ av + e₀) (gl : (1 - u) * (av + e₀) - η ≤ g) (g0 : 0 ≤ g)
    (e1 : (7 / 4 * D + 14) * (u * g) + (3 * D + 14) * η ≤ e₁)
    (l1 : (1 - u) * (g + e₁) - η ≤ loss) : -- --- CONCL ---
    w + e₀ ≤ (1 - u) * loss := by -- --- PROOF ---
  have Dη := mul_nonneg hD hη
  have uη := mul_le_mul_of_nonneg_right u0 hη
  have uD : u * ((3 * D + 14) * η) ≤ 1 / 16 * η := by
    have := mul_le_mul_of_nonneg_right
      (show u * (3 * D + 14) ≤ 1 / 16 by linarith only [Du, hu, mul_nonneg hD hu]) hη
    linarith only [this]
  -- the raise of the sum
  have l2 : (1 + (7 / 4 * D + 11) * u) * g + (3 * D + 12) * η ≤ (1 - u) * loss := by
    have m := mul_le_mul_of_nonneg_left l1 (by linarith only [u0] : 0 ≤ 1 - u)
    have S : g + (7 / 4 * D + 14) * (u * g) + (3 * D + 14) * η ≤ g + e₁ := by
      linarith only [e1]
    have m2 := mul_le_mul_of_nonneg_left S (mul_self_nonneg (1 - u))
    have c : 1 + (7 / 4 * D + 11) * u ≤ (1 - u) * (1 - u) * (1 + (7 / 4 * D + 14) * u) := by
      have p := mul_nonneg
        (show 0 ≤ 1 - 2 * ((7 / 4 * D + 14) * u) by linarith only [Du, hu, mul_nonneg hD hu]) hu
      have q := mul_nonneg (mul_nonneg hu hu)
        (show 0 ≤ 1 + (7 / 4 * D + 14) * u by positivity)
      have r := mul_nonneg (mul_nonneg hu hu) (show 0 ≤ (7 / 4 * D + 14) * u by positivity)
      linarith
    have m3 := mul_le_mul_of_nonneg_right c g0
    have z : (3 * D + 14) * η - η / 8 ≤ (1 - u) * (1 - u) * ((3 * D + 14) * η) := by
      have a := mul_nonneg (mul_nonneg hu hu) (show 0 ≤ (3 * D + 14) * η by
        linarith only [Dη, hη])
      linarith only [a, uD, uη, hη]
    linarith only [m, m2, m3, z, hη, uη, mul_nonneg hu hη]
  -- the value's side of the raise
  have l3 : (1 + (7 / 4 * D + 9) * u) * (av + e₀) + (3 * D + 10) * η ≤ (1 - u) * loss := by
    have γ : (7 / 4 * D + 11) * u ≤ 1 / 16 := by linarith only [Du, hu, mul_nonneg hD hu]
    have γ0 : 0 ≤ 1 + (7 / 4 * D + 11) * u := by positivity
    have m := mul_le_mul_of_nonneg_left gl γ0
    have c : 1 + (7 / 4 * D + 9) * u ≤ (1 + (7 / 4 * D + 11) * u) * (1 - u) := by
      have := mul_nonneg (show 0 ≤ 1 - (7 / 4 * D + 11) * u by linarith only [γ]) hu
      linarith only [this]
    have m1 := mul_le_mul_of_nonneg_right c s0
    have z := mul_le_mul_of_nonneg_right γ hη
    linarith only [l2, m, m1, z, hη]
  -- the raised distance covers the exact one
  have γ0 : 0 ≤ 1 + (7 / 4 * D + 9) * u := by positivity
  have m := mul_le_mul_of_nonneg_left big γ0
  have c : 1 ≤ (1 + (7 / 4 * D + 9) * u) * (1 - (3 / 2 * D + 4) * u) := by
    have p := mul_le_mul_of_nonneg_left Du
      (show 0 ≤ (7 / 4 * D + 9) * u by positivity)
    have q := mul_nonneg (show 0 ≤ D / 4 + 5 - (7 / 4 * D + 9) / 64 by linarith only [hD]) hu
    linarith only [p, q]
  have m1 := mul_le_mul_of_nonneg_right c Aw
  have z : (7 / 4 * D + 9) * u * ((2 * D + 2) * η) ≤ (D + 1) * η := by
    have a : (7 / 4 * D + 9) * u ≤ 1 / 2 := by linarith only [Du, hu, mul_nonneg hD hu]
    have := mul_le_mul_of_nonneg_right a (show 0 ≤ (2 * D + 2) * η by linarith only [Dη, hη])
    linarith only [this]
  have ue := mul_nonneg (show 0 ≤ (7 / 4 * D + 9) * u by positivity) e00
  linarith only [l3, m, m1, z, ue, Dη, hη]

/-- The two raises cover the distances and the computed error of the sums. -/
private theorem aux_loss {u η D A w₀ aw av e₀ g e₁ loss : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hD : 0 ≤ D) (hsmall : 16 * (D + 1) ^ 2 * u ≤ 1) (u0 : u ≤ 1 / 4096) (hA : 0 ≤ A)
    (hw : 0 ≤ w₀) (haw : (1 - (3 / 2 * D + 2) * u) * A - 2 * D * η ≤ aw)
    (haw0 : -(2 * D * η) ≤ aw) (hav : |av - (aw + w₀)| ≤ u * |aw + w₀| + η)
    (he₀ : 9 * (D + 1) * η ≤ e₀) (hg : |g - (av + e₀)| ≤ u * |av + e₀| + η)
    (he₁ : 1023 / 1024 * (2 * (D + 8) * u * g + 4 * (D + 4) * η) - η ≤ e₁)
    (hloss : |loss - (g + e₁)| ≤ u * |g + e₁| + η) : -- --- CONCL ---
    A + w₀ + e₀ ≤ (1 - u) * loss ∧ 0 ≤ loss := by -- --- PROOF ---
  have Du := aux_small hu hD hsmall u0
  have d := aux_distance hu hη hD u0 Du hA hw haw haw0 hav
  obtain ⟨s0, gl, g0, e1, l1, loss0⟩ := aux_sum_loss hu hη hD u0 d.2 he₀ hg he₁ hloss
  have e00 : 0 ≤ e₀ := le_trans (mul_nonneg (by linarith only [hD]) hη) he₀
  exact ⟨aux_keep hu hη hD u0 Du (add_nonneg hA hw) e00 d.1 s0 gl g0 e1 l1, loss0⟩

/-- The computed error of the sums covers the value's distance from the exact Lagrangian. -/
private theorem aux_close {u η N D X Mx M L E v e₀ : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hN : 0 ≤ N)
    (hD : 0 ≤ D) (hk : (2 * N + 2 * D + 36) * u ≤ 1 / 1024) (hDN : D ≤ N)
    (hnD : 16 * (N + 3 * D + 1) * (D + 1) * u ≤ 1) (hX : 0 ≤ X) (hXM : X ≤ Mx) (hL : |L| ≤ X)
    (hv : |v - L| ≤ (11 / 10 * N + 26 / 5 * D + 5) * (u * X)
      + (4 * N * D + 39 / 10 * N + 61 / 10 * D + 2) * η)
    (hE : E ≤ 16 * (u * Mx) + 8 * D * η)
    (hM : 49 / 50 * Mx - 3 * (1 + N + 5 * D) * η ≤ M)
    (he₀ : 1023 / 1024 * (2 * (2 * N + 2 * D + 36) * u * M)
      + (1 - u) * (4 * ((N + 4) * (D + 1))) * η - η ≤ e₀) : -- --- CONCL ---
    9 * (D + 1) * η ≤ e₀ ∧ |v - L| + u * |v| + η + E ≤ e₀ := by -- --- PROOF ---
  have Nη := mul_nonneg hN hη
  have Dη := mul_nonneg hD hη
  have NDη : 0 ≤ N * D * η := mul_nonneg (mul_nonneg hN hD) hη
  have Mx0 : 0 ≤ Mx := le_trans hX hXM
  have uMx := mul_nonneg hu Mx0
  have NuMx := mul_nonneg hN uMx
  have DuMx := mul_nonneg hD uMx
  have u1 : u ≤ 1 / 4096 := by
    have := mul_nonneg hN hu
    have := mul_nonneg hD hu
    have hk' : 36 * u ≤ 1 / 1024 := by linarith only [hk, mul_nonneg hN hu, mul_nonneg hD hu]
    linarith only [hk', hu]
  -- what the absolute errors of the sizes cost
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (2 * N + 2 * D + 36) * u := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by
    rw [hK]; exact mul_nonneg (by linarith only [hN, hD]) hu
  have K1 : K ≤ 1 / 512 := by rw [hK]; linarith only [hk]
  have e1 : 1023 / 1024 * (K * M) + (1 - u) * (4 * ((N + 4) * (D + 1))) * η - η ≤ e₀ := by
    have e : 1023 / 1024 * (2 * (2 * N + 2 * D + 36) * u * M) = 1023 / 1024 * (K * M) := by
      rw [hK]
    linarith only [he₀, e]
  have m1 := mul_le_mul_of_nonneg_left hM K0
  have m2 := mul_le_mul_of_nonneg_right K1
    (show 0 ≤ 3 * (1 + N + 5 * D) * η by linarith only [Nη, Dη, hη])
  -- the product `n D u` is small
  have nDu : (N + 4) * (D + 1) * u ≤ 1 := by
    have a := mul_nonneg (mul_nonneg hN hD) hu
    have b := mul_nonneg hN hu
    have c := mul_nonneg hD hu
    have d := mul_nonneg (mul_nonneg hD hD) hu
    linarith only [hnD, a, b, c, d, hu]
  have z : 4 * ((N + 4) * (D + 1)) * η - 4 * η
      ≤ (1 - u) * (4 * ((N + 4) * (D + 1))) * η := by
    have := mul_le_mul_of_nonneg_right nDu hη
    linarith only [this]
  -- the computed error, from below
  have uX : u * X ≤ u * Mx := mul_le_mul_of_nonneg_left hXM hu
  have low : (391 / 100 * N + 391 / 100 * D + 70) * (u * Mx)
      ≤ 1023 / 1024 * (K * (49 / 50 * Mx)) := by
    have e : 1023 / 1024 * (K * (49 / 50 * Mx))
        = 1023 / 1024 * (49 / 50) * 2 * (2 * (N * (u * Mx)) + 2 * (D * (u * Mx))
          + 36 * (u * Mx)) := by rw [hK]; ring
    linarith only [e, NuMx, DuMx, uMx]
  have he : (391 / 100 * N + 391 / 100 * D + 70) * (u * Mx)
      + (4 * (N * D) + 399 / 100 * N + 1595 / 100 * D + 9) * η ≤ e₀ := by
    linarith only [e1, m1, m2, z, low, Nη, Dη, hη, NDη]
  refine ⟨?_, ?_⟩
  · have a := mul_nonneg (show 0 ≤ 391 / 100 * N + 391 / 100 * D + 70 by
      linarith only [hN, hD]) uMx
    linarith only [he, a, Nη, Dη, hη, NDη]
  -- the value is at most the sizes and its error
  have va : |v| ≤ X + |v - L| := by
    have := abs_sub_abs_le_abs_sub v L
    linarith only [this, hL]
  have uv := mul_le_mul_of_nonneg_left va hu
  obtain ⟨c, hc⟩ : ∃ c, c = 11 / 10 * N + 26 / 5 * D + 5 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 4 * N * D + 39 / 10 * N + 61 / 10 * D + 2 := ⟨_, rfl⟩
  rw [← hc, ← ha] at hv
  have c0 : 0 ≤ c := by linarith only [hc, hN, hD]
  have a0 : 0 ≤ a * η := mul_nonneg (by linarith only [ha, hN, hD, mul_nonneg hN hD]) hη
  -- the small products of the coefficients and `u`
  have cu : u * c ≤ 1 / 100 * 1 := by
    have h : c ≤ 3 * (2 * N + 2 * D + 36) := by linarith only [hc, hN, hD]
    have := mul_le_mul_of_nonneg_left h hu
    linarith only [this, hk]
  have au : u * a ≤ 5 := by
    have e : (N + 4) * (D + 1) * u = u * (N * D) + u * N + 4 * (u * D) + 4 * u := by ring
    have := mul_nonneg hu hN
    have := mul_nonneg hu hD
    have := mul_nonneg hu (mul_nonneg hN hD)
    have e' : u * a = 4 * (u * (N * D)) + 39 / 10 * (u * N) + 61 / 10 * (u * D) + 2 * u := by
      rw [ha]; ring
    linarith
  -- the value's error and its rounding
  have v1 := mul_le_mul_of_nonneg_left hv hu
  have w1 := mul_le_mul_of_nonneg_right cu (mul_nonneg hu hX)
  have w2 := mul_le_mul_of_nonneg_right au hη
  have w3 := mul_le_mul_of_nonneg_left uX c0
  have w4 := mul_le_mul_of_nonneg_right hDN uMx
  linarith only [hv, v1, w1, w2, w3, w4, uv, uX, hE, he, NuMx, DuMx, uMx, Nη, Dη, NDη, hη, hc, ha,
    mul_le_mul_of_nonneg_right hc.le uMx, mul_le_mul_of_nonneg_right hc.ge uMx,
    mul_le_mul_of_nonneg_right ha.le hη, mul_le_mul_of_nonneg_right ha.ge hη]

/-- The computed distances of the neurons, summed. -/
private theorem aux_away {u η A : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {D : ℕ}
    (hk : (D : ℝ) * u ≤ 1 / 1024) (hD : 16 * ((D : ℝ) + 1) ^ 2 * u ≤ 1) (hA : 0 ≤ A)
    {τ w : Fin D → ℝ} (h0 : ∀ j, 0 ≤ τ j * w j) (hτ : (1 - 2 * u) * A ≤ ∑ j, τ j * w j)
    {s : SumTree (Fin D)} (hs : s.leaves.Perm Finset.univ.toList) {v : ℝ}
    (h : s.IsComputed u η (fun j => τ j * w j) v) : -- --- CONCL ---
    (1 - (3 / 2 * D + 2) * u) * A - 2 * D * η ≤ v ∧ -(2 * D * η) ≤ v := by -- --- PROOF ---
  have key := SumTree.abs_computed_sub_le hu hη h
  have hl : s.leaves.length = D := by
    rw [hs.length_eq, Finset.length_toList, Finset.card_univ, Fintype.card_fin]
  simp only [(hs.map _).sum_eq, Finset.sum_map_toList, abs_of_nonneg (h0 _), hl] at key
  have g := one_add_pow_le hu hk
  have D1 : (1 : ℝ) ≤ D := by
    have := s.one_le_length_leaves
    rw [hl] at this
    exact_mod_cast this
  have S0 : 0 ≤ ∑ j, τ j * w j := Finset.sum_nonneg fun j _ => h0 j
  have Du := mul_nonneg (by linarith only [D1] : 0 ≤ (D : ℝ)) hu
  have k1 := mul_le_mul_of_nonneg_right (sub_le_sub_right g 1) S0
  rw [add_sub_cancel_left] at k1
  -- the absolute errors grow by less than one unit
  have small : (2 * (D : ℝ) - 1) * ((1 + u) ^ D) ≤ 2 * D := by
    have m := mul_le_mul_of_nonneg_left g (by linarith only [D1] : 0 ≤ 2 * (D : ℝ) - 1)
    have t : (2 * (D : ℝ) - 1) * (D * u) ≤ 1 / 2 := by
      have := mul_nonneg (add_nonneg (mul_nonneg (by linarith only [D1] : 0 ≤ (D : ℝ))
        (by linarith only [D1] : 0 ≤ 6 * (D : ℝ))) (by linarith only [D1] : 0 ≤ 34 * (D : ℝ) + 16))
        hu
      linarith only [this, hD, Du]
    linarith only [m, t]
  have k2 := mul_le_mul_of_nonneg_right small hη
  have low : (1 - 1024 / 1023 * (D * u)) * (∑ j, τ j * w j) - 2 * D * η ≤ v := by
    linarith only [(abs_le.1 key).1, k1, k2]
  have c0 : 0 ≤ 1 - 1024 / 1023 * (D * u) := by linarith only [hk]
  refine ⟨?_, by linarith only [low, mul_nonneg c0 S0]⟩
  have m := mul_le_mul_of_nonneg_left hτ c0
  have q := mul_nonneg (mul_nonneg hu hA)
    (show 0 ≤ (3 / 2 - 1024 / 1023) * (D : ℝ) by linarith only [D1])
  have z := mul_nonneg (mul_nonneg hu hA) Du
  linarith only [low, m, q, z]


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardAffineNode_le {u η c₀ w₀ Y v M aw av e₀ g e₁ loss res : ℝ} {n D : ℕ} (hu : 0 ≤ u)
    (hη : 0 ≤ η) (hk : (2 * (n : ℝ) + 2 * D + 36) * u ≤ 1 / 1024)
    (hnD : 16 * ((n : ℝ) + 3 * D + 1) * ((D : ℝ) + 1) * u ≤ 1) {d e t : Fin n → ℝ}
    {hot : Fin D → Fin n} (hinj : Function.Injective hot) {A : Fin D → Fin n → ℝ}
    {c w δ sg β₀ β₁ p q ρ σ r s pm b B₀ B₁ cw μ τ a : Fin D → ℝ} (hw₀ : 0 ≤ w₀)
    (he : ∀ l, |e l| ≤ 1) (hδ : ∀ j, |δ j| ≤ w j) (hsg : ∀ j, |sg j| ≤ 1) (hp : ∀ j, 0 ≤ p j)
    (hq : ∀ j, 0 ≤ q j) (h₀ : ∀ j, β₀ j + sg j * ((∑ l, A j l * e l) + δ j) ≤ 0)
    (h₁ : ∀ j, β₁ j - sg j * ((∑ l, A j l * e l) + δ j) ≤ 0) (hrow : c₀ - w₀ + ∑ l, d l * e l ≤ Y)
    (hsubst : ∀ j, d (hot j) * e (hot j) = ρ j * ((∑ l, A j l * e l) + δ j) + σ j)
    (hsub : ∀ j, |r j - ρ j| * ((∑ l, |A j l|) + w j) + |s j - σ j|
      ≤ 16 * u * (|s j| + |r j| * (|c j| + (∑ l, |A j l|) + w j) + |d (hot j)|) + 8 * η)
    (hpm : ∀ j, |pm j - (p j - q j)| ≤ u * |p j - q j|) (hb : ∀ j, |b j - β₁ j| ≤ u * |β₁ j|)
    (ht : ∀ l, IsComputedSum u η (fun k : Option _ => k.elim (Function.extend hot 0 d l) (Sum.elim
      (fun j => r j * A j l) fun j => sg j * pm j * A j l)) (t l))
    (hv : IsComputedSum u η (fun k : Option _ => k.elim c₀ (Sum.elim s (Sum.elim (p * β₀) (Sum.elim
      (q * b) fun l : Fin n => -|t l|)))) v) (ha : ∀ j, IsComputedSum u 0 (|A j ·|) (a j))
    (hB₀ : ∀ j, |B₀ j - (|β₀ j| + a j)| ≤ u * (|β₀ j| + a j)) -- the sizes of the rounding
    (hB₁ : ∀ j, |B₁ j - (|b j| + a j)| ≤ u * (|b j| + a j))
    (hcw : ∀ j, |cw j - (|c j| + w j)| ≤ u * (|c j| + w j))
    (hμ : ∀ j, |μ j - (p j + q j)| ≤ u * (p j + q j))
    (hτ : ∀ j, |τ j - (|r j| + μ j)| ≤ u * (|r j| + μ j))
    (hM : IsComputedSum u η (fun k : Option _ => k.elim |c₀| (Sum.elim (fun l : Fin n => |d l|)
      (Sum.elim (|s ·|) (Sum.elim (fun j => |r j| * a j) (Sum.elim (p * B₀) (Sum.elim (q * B₁) (τ *
      cw))))))) M) (haw : IsComputedSum u η (τ * w) aw) (hav : |av - (aw + w₀)| ≤ u * |aw + w₀| + η)
    (he₀ : 1023 / 1024 * (2 * (2 * (n : ℝ) + 2 * D + 36) * u * M) + (1 - u) * (4 * (((n : ℝ) + 4) *
      ((D : ℝ) + 1))) * η - η ≤ e₀) (hg : |g - (av + e₀)| ≤ u * |av + e₀| + η)
    (he₁ : 1023 / 1024 * (2 * ((D : ℝ) + 8) * u * g + 4 * ((D : ℝ) + 4) * η) - η ≤ e₁)
    (hloss : |loss - (g + e₁)| ≤ u * |g + e₁| + η)
    (hres : |res - (v - loss)| ≤ u * |v - loss| + η) : -- --- CONCL ---
    res ≤ Y := by -- --- PROOF ---
  -- the orders of the sums
  choose st hst ht using ht
  choose sa hsa ha using ha
  obtain ⟨sv, hsv, hv⟩ := hv
  obtain ⟨sM, hsM, hM⟩ := hM
  obtain ⟨sW, hsW, haw⟩ := haw
  -- the sizes of the problem
  have Dn : D ≤ n := by simpa using Fintype.card_le_of_injective hot hinj
  have Dn' : (D : ℝ) ≤ n := by exact_mod_cast Dn
  have D0 := Nat.cast_nonneg (α := ℝ) D
  have n0 := Nat.cast_nonneg (α := ℝ) n
  have nu := mul_nonneg n0 hu
  have Du := mul_nonneg D0 hu
  have u0 : u ≤ 1 / 4096 := by linarith only [hk, nu, Du, hu]
  have hD : 16 * ((D : ℝ) + 1) ^ 2 * u ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right
      (show (D : ℝ) + 1 ≤ n + 3 * D + 1 by linarith only [n0, D0])
      (mul_nonneg (by linarith only [D0] : 0 ≤ 16 * ((D : ℝ) + 1)) hu)
    linarith only [h, hnD]
  -- the exact 1-norms and their computed values
  have w0 : ∀ j, 0 ≤ w j := fun j => (abs_nonneg _).trans (hδ j)
  have P0 : ∀ j, 0 ≤ ∑ l, |A j l| := fun j => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ca : ∀ j, 1022 / 1023 * (∑ l, |A j l|) ≤ a j := by
    intro j
    have key := SumTree.abs_computed_sub_le_univ hu le_rfl (hsa j) (ha j) (by
      simp only [Fintype.card_fin]; linarith only [hk, nu, Du, hu])
    simp only [Fintype.card_fin, abs_abs, mul_zero, add_zero] at key
    have k := mul_le_mul_of_nonneg_right
      (show (n : ℝ) * u ≤ 1 / 1024 by linarith only [hk, nu, Du, hu]) (P0 j)
    linarith only [(abs_le.1 key).1, k]
  have terms := fun j => aux_terms (c := c j) (r := r j) hu u0 (hp j) (hq j) (w0 j) (P0 j) (ca j)
    (hb j) (hB₀ j) (hB₁ j) (hcw j) (hμ j) (hτ j)
  -- the duality, the entries and the final sum, on the row without the neurons' own factors
  obtain ⟨d', hd'⟩ : ∃ d', d' = Function.extend hot 0 d := ⟨_, rfl⟩
  rw [← hd'] at ht
  have hown : ∀ j, d' (hot j) = 0 := fun j => by rw [hd']; exact hinj.extend_apply _ _ j
  have hrest : ∀ l, (∀ j, hot j ≠ l) → d' l = d l := fun l h => by
    rw [hd']; exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => h j hj
  have dual := aux_duality (r := r) (s := s) hinj hown hrest he hδ hsg hp hq h₀ h₁ hrow hsubst
  obtain ⟨split1, split2⟩ := aux_split_abs hinj hown hrest
  have ent := aux_entries hu hη (by linarith only [hk, nu, Du, hu]) hD split1 hsg hp hq hpm hst ht
  have cv := SumTree.abs_computed_sub_le_univ hu hη hsv hv (by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]; push_cast
    linarith only [hk, nu, Du, hu, mul_le_mul_of_nonneg_right Dn' hu])
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Option.elim, Sum.elim_inl, Sum.elim_inr,
    Pi.mul_apply, Fintype.card_option, Fintype.card_sum, Fintype.card_fin, abs_neg, abs_abs,
    abs_mul,    abs_of_nonneg (hp _), abs_of_nonneg (hq _), Finset.sum_neg_distrib] at cv
  push_cast at cv
  rw [show (n : ℝ) + 3 * D + 1 = D + (D + (D + n)) + 1 by ring] at hnD
  -- the computed sizes
  have cM := aux_tree (m := D + D + D + n + 1) hu hη (x := fun k => k.elim |c₀|
      (Sum.elim (fun l => |d l|) (Sum.elim (fun j => |s j|) (Sum.elim (fun j => |r j| * a j)
        (Sum.elim (fun j => p j * B₀ j) (Sum.elim (fun j => q j * B₁ j) fun j => τ j * cw j))))))
    (by
      rintro (_ | l | j | j | j | j | j)
      exacts [abs_nonneg _, abs_nonneg _, abs_nonneg _,
        mul_nonneg (abs_nonneg _) (terms j).2.2.2.2.1,
        mul_nonneg (hp j) (terms j).2.2.2.2.2.1, mul_nonneg (hq j) (terms j).2.2.2.2.2.2.1,
        mul_nonneg (terms j).2.2.2.2.2.2.2.2.1 (terms j).2.2.2.2.2.2.2.1])
    hsM hM (by
      push_cast; linarith only [hk, nu, Du, hu, mul_le_mul_of_nonneg_right Dn' hu])
    (by simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]; omega)
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Option.elim, Sum.elim_inl, Sum.elim_inr,
    Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at cM
  push_cast at cM
  -- the computed distances
  have away := aux_away (A := ∑ j, (|r j| + p j + q j) * w j) (τ := τ) (w := w) hu hη
    (by linarith only [hk, nu, Du, hu]) hD
    (Finset.sum_nonneg fun j _ =>
      mul_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (hp j)) (hq j)) (w0 j))
    (fun j => mul_nonneg (terms j).2.2.2.2.2.2.2.2.1 (w0 j)) (by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (terms j).2.2.2.2.2.2.2.2.2 (w0 j)) hsW haw
  -- the sizes, as the sum of their parts
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = |c₀| + ∑ j, |s j| := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (∑ l, |d l|) + (∑ j, |r j| * ∑ l, |A j l|)
      + ∑ j, (p j + q j) * ∑ l, |A j l| := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ j, (p j * |β₀ j| + q j * |β₁ j|) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ j, |r j| * (|c j| + w j) + ∑ j, (p j + q j) * (|c j| + w j) :=
    ⟨_, rfl⟩
  have S00 : 0 ≤ S₀ := hS₀ ▸ add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have R0 : 0 ≤ R := by
    rw [hR]
    exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (P0 j)))
      (Finset.sum_nonneg fun j _ => mul_nonneg (add_nonneg (hp j) (hq j)) (P0 j))
  -- the parts of the sizes are not negative
  have B0 : 0 ≤ B := hB ▸ Finset.sum_nonneg fun j _ =>
    add_nonneg (mul_nonneg (hp j) (abs_nonneg _)) (mul_nonneg (hq j) (abs_nonneg _))
  have W0 : 0 ≤ W := by
    rw [hW]
    exact add_nonneg (Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (w0 j)))
      (Finset.sum_nonneg fun j _ =>
        mul_nonneg (add_nonneg (hp j) (hq j)) (add_nonneg (abs_nonneg _) (w0 j)))
  rw [← hR] at ent
  -- the offsets of the sides
  have G : |(∑ j, p j * β₀ j) + (∑ j, q j * b j) - ∑ j, (p j * β₀ j + q j * β₁ j)| ≤ u * B := by
    rw [Finset.sum_add_distrib, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, hB,
      Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hq j)]
    have h := mul_le_mul_of_nonneg_left (hb j) (hq j)
    linarith only [h, mul_nonneg hu (mul_nonneg (hp j) (abs_nonneg (β₀ j)))]
  -- the sizes of the offsets as computed
  have Q : (∑ j, p j * |β₀ j|) + (∑ j, q j * |b j|) ≤ (1 + u) * B := by
    rw [← Finset.sum_add_distrib, hB, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h : |b j| ≤ (1 + u) * |β₁ j| := by
      linarith only [abs_sub_abs_le_abs_sub (b j) (β₁ j), hb j]
    have h' := mul_le_mul_of_nonneg_left h (hq j)
    linarith only [h', mul_nonneg hu (mul_nonneg (hp j) (abs_nonneg (β₀ j)))]
  -- the value and its error, from the final sum
  have value := aux_value (N := n) (D := D) (X := S₀ + R + B) (S₀ := S₀) (R := R) (B := B)
    (F := c₀ + ∑ j, s j) (G := (∑ j, p j * β₀ j) + ∑ j, q j * b j)
    (G' := ∑ j, (p j * β₀ j + q j * β₁ j)) (T := ∑ l, |t l|)
    (T' := ∑ l, |d' l + (∑ j, r j * A j l) + ∑ j, sg j * (p j - q j) * A j l|) (v := v)
    (Q := (∑ j, p j * |β₀ j|) + ∑ j, q j * |b j|) hu hη n0 D0 hk Dn'
    (by linarith only [hnD]) S00 R0 B0 rfl ent.2 ent.1 G Q (by
      refine le_of_eq_of_le (congrArg _ (congrArg _ (by ring))) (cv.trans (le_of_eq ?_))
      rw [hS₀]; ring)
  -- the exact value is at most the sizes
  have L : |c₀ + (∑ j, s j) + (∑ j, (p j * β₀ j + q j * β₁ j))
      - (∑ l, |d' l + (∑ j, r j * A j l) + ∑ j, sg j * (p j - q j) * A j l|)| ≤ S₀ + R + B := by
    have h1 : |∑ j, (p j * β₀ j + q j * β₁ j)| ≤ B := by
      rw [hB]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (hp j), abs_of_nonneg (hq j)]
    have h2 : |∑ j, s j| ≤ ∑ j, |s j| := Finset.abs_sum_le_sum_abs _ _
    have h3 : 0 ≤ ∑ l, |d' l + (∑ j, r j * A j l) + ∑ j, sg j * (p j - q j) * A j l| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg h3, hS₀]
    exact add_le_add ((abs_add_three _ _ _).trans
      (add_le_add (add_le_add le_rfl h2) h1)) ent.2 |>.trans (le_of_eq (by ring))
  -- what the substitution misses
  have E : ∑ j, (|r j - ρ j| * ((∑ l, |A j l|) + w j) + |s j - σ j|)
      ≤ 16 * (u * (S₀ + R + B + W)) + 8 * D * η := by
    refine (Finset.sum_le_sum fun j _ => hsub j).trans ?_
    have e : ∑ j, (16 * u * (|s j| + |r j| * (|c j| + (∑ l, |A j l|) + w j) + |d (hot j)|)
          + 8 * η)
        = 16 * u * ((∑ j, |s j|) + (∑ j, |r j| * ∑ l, |A j l|)
          + (∑ j, |r j| * (|c j| + w j)) + ∑ j, |d (hot j)|) + 8 * D * η := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_add_distrib]
      congr 1
      · exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
      · ring
    rw [e, mul_assoc 16 u]
    refine add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hu)
      (by norm_num)) _
    have pq : 0 ≤ ∑ j, (p j + q j) * (|c j| + w j) := Finset.sum_nonneg fun j _ =>
      mul_nonneg (add_nonneg (hp j) (hq j)) (add_nonneg (abs_nonneg _) (w0 j))
    -- the multipliers' parts are not negative
    have pa : 0 ≤ ∑ j, (p j + q j) * ∑ l, |A j l| := Finset.sum_nonneg fun j _ =>
      mul_nonneg (add_nonneg (hp j) (hq j)) (P0 j)
    linarith only [hS₀, hR, hW, split2, pq, pa, B0, abs_nonneg c₀]
  -- the computed sizes against the exact ones
  have size : 49 / 50 * (S₀ + R + B + W) - 3 * (1 + n + 5 * D) * η ≤ M := by
    have s1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (terms j).1
    have s2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (terms j).2.1
    have s3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (terms j).2.2.1
    have s4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (terms j).2.2.2.1
    rw [← Finset.mul_sum] at s1 s2 s3 s4
    have e : (∑ j, p j * (|β₀ j| + ∑ l, |A j l|)) + (∑ j, q j * (|β₁ j| + ∑ l, |A j l|))
        = B + ∑ j, (p j + q j) * ∑ l, |A j l| := by
      rw [hB, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have f : ∑ j, (|r j| + p j + q j) * (|c j| + w j) = W := by
      rw [hW, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [f] at s4
    have Sd : 0 ≤ ∑ l, |d l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith only [cM, s1, s2, s3, s4, e, hS₀, hR, S00, R0, B0, W0, Sd, abs_nonneg c₀,
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (s j)]
  -- the computed error of the sums, the raises and the last subtraction
  have close := aux_close (N := n) (D := D) (X := S₀ + R + B) (Mx := S₀ + R + B + W) hu hη n0 D0
    hk Dn' (by linarith only [hnD]) (add_nonneg (add_nonneg S00 R0) B0)
    (le_add_of_nonneg_right W0) L value E size he₀
  obtain ⟨l1, l2⟩ := aux_loss hu hη D0 hD u0
    (Finset.sum_nonneg fun j _ =>
      mul_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (hp j)) (hq j)) (w0 j))
    hw₀ away.1 away.2 hav close.1 hg he₁ hloss
  have last : |v - loss| ≤ |v| + loss := (abs_sub _ _).trans_eq (by rw [abs_of_nonneg l2])
  have k := mul_le_mul_of_nonneg_left last hu
  have q := (abs_le.1 (le_refl |v - (c₀ + (∑ j, s j) + (∑ j, (p j * β₀ j + q j * β₁ j))
    - (∑ l, |d' l + (∑ j, r j * A j l) + ∑ j, sg j * (p j - q j) * A j l|))|)).2
  linarith only [(abs_le.1 hres).2, k, l1, close.2, q, dual]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
