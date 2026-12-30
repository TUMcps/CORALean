module

public import CORALean.Global.Float.SumTreeErrorUniv

@[expose] public section

/-!
# The computed bound with multipliers holds after its raise

A form `b + Σ w_l β_l` on factors in `[-1, 1]` that satisfy rows `C_i β ≤ d_i` is at least
`b - |w + μ C|₁ - μ d` for any multipliers `μ ≥ 0`. The bound is computed in floating point from
rows that are rounded themselves, and so is the bound without multipliers. Less the outward error
of the sizes `|b| + |w|₁ + μ s` and a share of the multipliers, the larger one is at most the form.
This is the bound of a node in the search over the splits of ReLUs, and the test for empty nodes.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `q` – number of factors
* `j` – number of rows with a multiplier
* `b` – constant of the form
* `w` – coefficients of the form
* `β` – factors
* `μ` – multipliers
* `s` – sizes of the rows
* `d` – exact offsets of the rows
* `d'` – computed offsets
* `C` – exact entries of the rows
* `C'` – computed entries
* `st` – orders of the combined entries
* `sv` – order of the bound with multipliers
* `sM` – order of the sizes
* `s₀` – order of the bound without multipliers
* `t` – computed combined entries `w + μ C'`
* `v` – computed bound with multipliers
* `v₀` – computed bound without multipliers
* `M` – computed sizes
* `loss` – computed error
* `r` – computed bound less the error

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hk` – there are few enough factors and rows for the formula
* `hμ` – the multipliers are not negative
* `hβ` – the factors are in `[-1, 1]`
* `h` – they satisfy the exact rows
* `hs` – the sizes are not negative
* `hrow` – a computed row differs from the exact one by a few roundings of its size
* `hsize` – and is hardly larger than its size
* `hst` – a combined entry sums its coefficient and all rows
* `hsv` – the bound sums the constant, all entries and all offsets
* `hsM` – the sizes sum the constant, all coefficients and all rows
* `hs₀` – the bound without multipliers sums the constant and all coefficients
* `ht` – the combined entries are computed
* `hv` – the bound with multipliers is computed
* `hv₀` – the bound without multipliers is computed
* `hM` – the sizes are computed
* `hloss` – `loss` is `2 (k + 4) u M + 4 N η + 4 (3 q + 16) η Σ μ` with `k = 2 q + 3 j + 24` and
  `N = (q + 1) (3 j + 4)`, up to its own rounding and a flush to zero
* `hr` – `r` is the larger bound less `loss`, rounded

## Conclusion
* the computed bound is at most the form
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Weak duality with rows that miss the exact ones. -/
private theorem aux_duality {q j : ℕ} {w β : Fin q → ℝ} {μ d d' : Fin j → ℝ}
    {C C' : Fin j → Fin q → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hβ : ∀ l, |β l| ≤ 1)
    (h : ∀ i, ∑ l, C i l * β l ≤ d i) : -- --- CONCL ---
    -(∑ l, |w l + ∑ i, μ i * C' i l|) - (∑ i, μ i * d' i)
      - ∑ i, μ i * ((∑ l, |C' i l - C i l|) + |d' i - d i|) ≤ ∑ l, w l * β l := by -- --- PROOF ---
  -- a computed row holds up to its errors
  have h1 : ∀ i, μ i * ∑ l, C' i l * β l
      ≤ μ i * d' i + μ i * ((∑ l, |C' i l - C i l|) + |d' i - d i|) := by
    intro i
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hμ i)
    have h2 : ∑ l, C' i l * β l ≤ ∑ l, C i l * β l + ∑ l, |C' i l - C i l| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      have h3 := (le_abs_self _).trans (abs_mul (C' i l - C i l) (β l)).le
      have h4 := h3.trans (mul_le_of_le_one_right (abs_nonneg _) (hβ l))
      linarith
    linarith [h i, neg_abs_le (d' i - d i)]
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [Finset.sum_add_distrib] at h2
  -- the combined form is at least minus the sum of its magnitudes
  have h3 : -(∑ l, |w l + ∑ i, μ i * C' i l|) ≤ ∑ l, (w l + ∑ i, μ i * C' i l) * β l := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have h4 := (abs_mul (w l + ∑ i, μ i * C' i l) (β l)).le.trans
      (mul_le_of_le_one_right (abs_nonneg _) (hβ l))
    linarith [(abs_le.1 h4).1]
  have h5 : ∑ l, (w l + ∑ i, μ i * C' i l) * β l
      = ∑ l, w l * β l + ∑ i, μ i * ∑ l, C' i l * β l := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  linarith

/-- The errors of the combined entries, together. -/
private theorem aux_entries {q j : ℕ} {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hk : ((j : ℝ) + 1) * u ≤ 1 / 1024) {w t : Fin q → ℝ} {μ : Fin j → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {C' : Fin j → Fin q → ℝ} {st : Fin q → SumTree (Option (Fin j))}
    (hst : ∀ l, (st l).leaves.Perm Finset.univ.toList)
    (ht : ∀ l, (st l).IsComputed u η (fun a => a.elim (w l) fun i => μ i * C' i l)
      (t l)) : -- --- CONCL ---
    |(∑ l, |t l|) - (∑ l, |w l + ∑ i, μ i * C' i l|)|
      ≤ 1024 / 1023 * ((j + 1) * u) * (∑ l, |w l| + ∑ i, μ i * ∑ l, |C' i l|)
        + 1024 / 1023 * (2 * j + 1) * (q * η) := by -- --- PROOF ---
  have h1 : ∀ l, |t l - (w l + ∑ i, μ i * C' i l)|
      ≤ 1024 / 1023 * ((j + 1) * u) * (|w l| + ∑ i, μ i * |C' i l|)
        + 1024 / 1023 * (2 * j + 1) * η := by
    intro l
    have key := SumTree.abs_computed_sub_le_univ hu hη (hst l) (ht l) (by simpa using hk)
    simp only [Fintype.sum_option, Option.elim, Fintype.card_option, Fintype.card_fin, abs_mul,
      abs_of_nonneg (hμ _)] at key
    push_cast at key
    rwa [show (2 : ℝ) * (j + 1) - 1 = 2 * j + 1 by ring] at key
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun l _ => (abs_abs_sub_abs_le_abs_sub _ _).trans (h1 l)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine le_of_eq ?_
  ring

/-- The raise pays for errors of half its size. -/
private theorem aux_final {u η K Y M Z G g v loss r : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hK : 28 * u ≤ K) (hK1 : K ≤ 1 / 1024) (hY : 0 ≤ Y) (hG : 0 ≤ G) (hZ : 4 * η ≤ Z)
    (hM : 1022 / 1024 * Y - 2 * Z ≤ M) (hv : v ≤ g + 9 / 8 * (K * Y) + 5 / 2 * Z + 61 / 16 * G)
    (hv' : |v| ≤ 2 * Y + 4 * Z + 4 * G)
    (hloss : 1023 / 1024 * (2 * K * M + 4 * Z + 4 * G) - η ≤ loss)
    (hr : |r - (v - loss)| ≤ u * |v - loss| + η) : -- --- CONCL ---
    r ≤ g := by -- --- PROOF ---
  have hu1 : u ≤ 1 / 28672 := by linarith
  have K0 : 0 ≤ K := by linarith
  have KY : 0 ≤ K * Y := by positivity
  -- the loss from the exact sizes
  have h1 := mul_le_mul_of_nonneg_left hM K0
  have h2 := mul_le_mul_of_nonneg_right hK1 (by linarith : 0 ≤ Z)
  have h3 : 0 ≤ loss := by linarith
  -- its own rounding
  have h4 : u * |v - loss| ≤ u * (2 * Y + 4 * Z + 4 * G) + u * loss := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hu
    exact (abs_sub v loss).trans (add_le_add hv' (abs_of_nonneg h3).le)
  have h5 := mul_le_mul_of_nonneg_right hK hY
  have h6 := mul_le_mul_of_nonneg_right hu1 (by linarith : 0 ≤ Z)
  have h7 := mul_le_mul_of_nonneg_right hu1 hG
  have h8 := mul_le_mul_of_nonneg_right hu1 h3
  linarith [(abs_le.1 hr).2]

/-- The sizes of the combined entries and of the final sum. -/
private theorem aux_sizes {a₁ B W A Rc Rd T T' Y Z z₁ G : ℝ} (h₁ : 0 ≤ a₁) (a1 : a₁ ≤ 1 / 1024)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hA : 0 ≤ A) (hRd : 0 ≤ Rd) (hY : Y = B + W + A) (hY0 : 0 ≤ Y)
    (hG : 0 ≤ G) (hz : z₁ ≤ Z) (hR : Rc + Rd ≤ 257 / 256 * A + 15 / 4 * G) (hT' : T' ≤ W + Rc)
    (hT : |T - T'| ≤ 1024 / 1023 * a₁ * (W + Rc) + 1024 / 1023 * z₁) : -- --- CONCL ---
    |T - T'| ≤ 1030 / 1024 * (a₁ * Y) + 1 / 256 * G + 1024 / 1023 * z₁ ∧
      B + T + Rd ≤ 129 / 128 * Y + 121 / 32 * G + 1024 / 1023 * Z := by -- --- PROOF ---
  have e1 := mul_le_mul_of_nonneg_left (by linarith : W + Rc ≤ 257 / 256 * Y + 15 / 4 * G) h₁
  have g1 := mul_le_mul_of_nonneg_right a1 hG
  have y1 := mul_le_mul_of_nonneg_right a1 hY0
  have y0 := mul_nonneg h₁ hY0
  have h : |T - T'| ≤ 1030 / 1024 * (a₁ * Y) + 1 / 256 * G + 1024 / 1023 * z₁ := by linarith
  exact ⟨h, by linarith [(abs_le.1 h).2]⟩

/-- The errors of the combined entries, of the final sum and of the rows, in one unit. -/
private theorem aux_numbers {u K a₁ a₂ X A T T' D E Y Z z₁ z₂ G v g b : ℝ} (hu : 0 ≤ u)
    (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) (hK : a₁ + a₂ + 16 * u ≤ K) (a2 : a₂ ≤ 1 / 1024) (hY0 : 0 ≤ Y)
    (hAY : A ≤ Y) (hG : 0 ≤ G) (hZ : 0 ≤ Z) (hz : z₁ + z₂ ≤ Z) (hz₂ : z₂ ≤ Z)
    (hE : E ≤ 16 * (u * A) + 15 / 4 * G)
    (hT : |T - T'| ≤ 1030 / 1024 * (a₁ * Y) + 1 / 256 * G + 1024 / 1023 * z₁)
    (hX : X ≤ 129 / 128 * Y + 121 / 32 * G + 1024 / 1023 * Z) (hbX : |b - T - D| ≤ X)
    (hv : |v - (b - T - D)| ≤ 1024 / 1023 * a₂ * X + 1024 / 1023 * z₂)
    (hg : b - T' - D - E ≤ g) : -- --- CONCL ---
    v ≤ g + 9 / 8 * (K * Y) + 5 / 2 * Z + 61 / 16 * G ∧
      |v| ≤ 2 * Y + 4 * Z + 4 * G := by -- --- PROOF ---
  have e2 := mul_le_mul_of_nonneg_left hX h₂
  have g2 := mul_le_mul_of_nonneg_right a2 hG
  have y2 := mul_le_mul_of_nonneg_right a2 hY0
  have z2 := mul_le_mul_of_nonneg_right a2 hZ
  have p2 := mul_nonneg h₂ hY0
  have hv' : |v - (b - T - D)| ≤ 1034 / 1024 * (a₂ * Y) + 1 / 128 * G + 1 / 512 * Z
      + 1024 / 1023 * z₂ := by linarith
  constructor
  · -- all relative errors in the unit `K Y`
    have k1 := mul_le_mul_of_nonneg_right hK hY0
    have uA := mul_le_mul_of_nonneg_left hAY hu
    have p1 := mul_nonneg h₁ hY0
    have p3 := mul_nonneg hu hY0
    linarith [(abs_le.1 hT).1, (abs_le.1 hv').2]
  · have := abs_sub_abs_le_abs_sub v (b - T - D)
    linarith

/-- The rows, weighted by their multipliers. -/
private theorem aux_weighted {q j : ℕ} {u η Q : ℝ} {μ s d d' : Fin j → ℝ}
    {C C' : Fin j → Fin q → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hrow : ∀ i, (∑ l, |C' i l - C i l|) + |d' i - d i| ≤ 16 * (u * s i) + Q * η)
    (hsize : ∀ i, (∑ l, |C' i l|) + |d' i| ≤ 257 / 256 * s i + Q * η) : -- --- CONCL ---
    ∑ i, μ i * ((∑ l, |C' i l - C i l|) + |d' i - d i|)
        ≤ 16 * (u * ∑ i, μ i * s i) + Q * (η * ∑ i, μ i) ∧
      (∑ i, μ i * ∑ l, |C' i l|) + ∑ i, μ i * |d' i|
        ≤ 257 / 256 * (∑ i, μ i * s i) + Q * (η * ∑ i, μ i) := by -- --- PROOF ---
  constructor
  · refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hμ i)).trans ?_
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact (congrArg₂ _ (Finset.sum_congr rfl fun i _ => by ring)
      (Finset.sum_congr rfl fun i _ => by ring)).le
  · rw [← Finset.sum_add_distrib]
    simp only [← mul_add]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsize i) (hμ i)).trans ?_
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact (congrArg₂ _ (Finset.sum_congr rfl fun i _ => by ring)
      (Finset.sum_congr rfl fun i _ => by ring)).le

/-- The combined entries are at most as large as the rows, weighted. -/
private theorem aux_combined {q j : ℕ} {w : Fin q → ℝ} {μ d' : Fin j → ℝ}
    {C' : Fin j → Fin q → ℝ} (hμ : ∀ i, 0 ≤ μ i) : -- --- CONCL ---
    ∑ l, |w l + ∑ i, μ i * C' i l| ≤ (∑ l, |w l|) + ∑ i, μ i * ∑ l, |C' i l| ∧
      |∑ i, μ i * d' i| ≤ ∑ i, μ i * |d' i| := by -- --- PROOF ---
  have h : ∀ f : Fin j → ℝ, |∑ i, μ i * f i| ≤ ∑ i, μ i * |f i| := fun f =>
    (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => by
      rw [abs_mul, abs_of_nonneg (hμ i)]))
  refine ⟨?_, h _⟩
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun l _ => (abs_add_le _ _).trans (add_le_add_right (h _) _)

/-- The absolute errors of the sums are at most the share of the formula. -/
private theorem aux_shares {η Q J F : ℝ} (hη : 0 ≤ η) (hQ : 0 ≤ Q) (hJ : 0 ≤ J)
    (hF : 0 ≤ F) : -- --- CONCL ---
    0 ≤ (3 * Q + 16) * η * F ∧ (10 * Q + 60) * (η * F) ≤ 15 / 4 * ((3 * Q + 16) * η * F) ∧
      0 ≤ (2 * J + 1) * (Q * η) ∧ 0 ≤ (2 * (Q + J + 1) - 1) * η ∧
      (2 * J + 1) * (Q * η) + (2 * (Q + J + 1) - 1) * η ≤ (Q + 1) * (3 * J + 4) * η ∧
      4 * η ≤ (Q + 1) * (3 * J + 4) * η := by -- --- PROOF ---
  have h1 := mul_nonneg hQ hη
  have h2 := mul_nonneg hJ hη
  have h3 := mul_nonneg hQ h2
  have h4 := mul_nonneg hη hF
  have h5 := mul_nonneg hQ h4
  exact ⟨by positivity, by linarith, by positivity, by linarith, by linarith, by linarith⟩

/-- The relative errors of the sums are at most the share of the formula. -/
private theorem aux_factors {u Q J : ℝ} (hu : 0 ≤ u) (hQ : 0 ≤ Q) (hJ : 0 ≤ J)
    (hk : (2 * Q + 3 * J + 28) * u ≤ 1 / 1024) :
    0 ≤ (J + 1) * u ∧ (J + 1) * u ≤ 1 / 1024 ∧ 0 ≤ (Q + J + 1) * u ∧ (Q + J + 1) * u ≤ 1 / 1024 ∧
      (J + 1) * u + (Q + J + 1) * u + 16 * u ≤ (2 * Q + 3 * J + 28) * u := by
  have h1 := mul_nonneg hQ hu
  have h2 := mul_nonneg hJ hu
  exact ⟨by positivity, by linarith, by positivity, by linarith, by linarith⟩

/-- The error of the final sum. -/
private theorem aux_total {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {q j : ℕ}
    (hk : ((q : ℝ) + j + 1) * u ≤ 1 / 1024) {b v : ℝ} {t : Fin q → ℝ} {μ d' : Fin j → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {sv : SumTree (Option (Fin q ⊕ Fin j))}
    (hsv : sv.leaves.Perm Finset.univ.toList) (hv : sv.IsComputed u η
      (fun a => a.elim b (Sum.elim (fun l => -|t l|) fun i => -(μ i * d' i))) v) : -- --- CONCL ---
    |v - (b - (∑ l, |t l|) - ∑ i, μ i * d' i)|
      ≤ 1024 / 1023 * (((q : ℝ) + j + 1) * u) * (|b| + (∑ l, |t l|) + ∑ i, μ i * |d' i|)
        + 1024 / 1023 * ((2 * ((q : ℝ) + j + 1) - 1) * η) := by -- --- PROOF ---
  have cv := SumTree.abs_computed_sub_le_univ hu hη hsv hv (by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]; push_cast; exact hk)
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Option.elim, Sum.elim_inl, Sum.elim_inr,
    Fintype.card_option, Fintype.card_sum, Fintype.card_fin, abs_neg, abs_abs, abs_mul,
    abs_of_nonneg (hμ _), Finset.sum_neg_distrib] at cv
  push_cast at cv
  rw [mul_assoc (1024 / 1023) (2 * ((q : ℝ) + j + 1) - 1), ← sub_eq_add_neg, ← add_sub_assoc,
    ← sub_eq_add_neg, ← add_assoc] at cv
  exact cv

/-- The bound at the multipliers before the raise. -/
private theorem aux_bound {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {q j : ℕ}
    (hk : (2 * (q : ℝ) + 3 * j + 28) * u ≤ 1 / 1024) {b g : ℝ} {w : Fin q → ℝ}
    {μ s d d' : Fin j → ℝ} {C C' : Fin j → Fin q → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hs : ∀ i, 0 ≤ s i)
    (hrow : ∀ i, (∑ l, |C' i l - C i l|) + |d' i - d i|
      ≤ 16 * (u * s i) + (10 * (q : ℝ) + 60) * η)
    (hsize : ∀ i, (∑ l, |C' i l|) + |d' i| ≤ 257 / 256 * s i + (10 * (q : ℝ) + 60) * η)
    {st : Fin q → SumTree (Option (Fin j))} {sv : SumTree (Option (Fin q ⊕ Fin j))}
    (hst : ∀ l, (st l).leaves.Perm Finset.univ.toList) (hsv : sv.leaves.Perm Finset.univ.toList)
    {t : Fin q → ℝ} {v : ℝ}
    (ht : ∀ l, (st l).IsComputed u η (fun a => a.elim (w l) fun i => μ i * C' i l) (t l))
    (hv : sv.IsComputed u η
      (fun a => a.elim b (Sum.elim (fun l => -|t l|) fun i => -(μ i * d' i))) v)
    (hg : b - (∑ l, |w l + ∑ i, μ i * C' i l|) - (∑ i, μ i * d' i)
      - ∑ i, μ i * ((∑ l, |C' i l - C i l|) + |d' i - d i|) ≤ g) : -- --- CONCL ---
    v ≤ g + 9 / 8 * ((2 * (q : ℝ) + 3 * j + 28) * u * (|b| + (∑ l, |w l|) + ∑ i, μ i * s i))
        + 5 / 2 * (((q : ℝ) + 1) * (3 * j + 4) * η)
        + 61 / 16 * ((3 * (q : ℝ) + 16) * η * ∑ i, μ i) ∧
      |v| ≤ 2 * (|b| + (∑ l, |w l|) + ∑ i, μ i * s i) + 4 * (((q : ℝ) + 1) * (3 * j + 4) * η)
        + 4 * ((3 * (q : ℝ) + 16) * η * ∑ i, μ i) := by -- --- PROOF ---
  obtain ⟨f1, f2, f3, f4, f5⟩ := aux_factors hu (Nat.cast_nonneg q) (Nat.cast_nonneg j) hk
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := aux_shares hη (Nat.cast_nonneg q) (Nat.cast_nonneg j)
    (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hμ i)
  have W0 : 0 ≤ ∑ l, |w l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have A0 : 0 ≤ ∑ i, μ i * s i := Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (hs i)
  have R0 : 0 ≤ ∑ i, μ i * |d' i| :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (abs_nonneg _)
  have B0 := add_nonneg (abs_nonneg b) W0
  have Y0 := add_nonneg B0 A0
  obtain ⟨hE, hR⟩ := aux_weighted hμ hrow hsize
  obtain ⟨hT', hD⟩ := aux_combined (w := w) (d' := d') (C' := C') hμ
  -- the combined entries and the sum
  have hT := aux_entries hu hη f2 hμ hst ht
  rw [mul_assoc (1024 / 1023) (2 * (j : ℝ) + 1)] at hT
  have cv := aux_total hu hη f4 hμ hsv hv
  obtain ⟨s1, s2⟩ := aux_sizes (Z := ((q : ℝ) + 1) * (3 * j + 4) * η) f1 f2 (abs_nonneg b) W0 A0
    R0 rfl Y0 n1 ((le_add_of_nonneg_right n4).trans n5) (hR.trans (add_le_add_right n2 _)) hT' hT
  refine aux_numbers (A := ∑ i, μ i * s i) hu f1 f3 f5 f4 Y0 (le_add_of_nonneg_left B0) n1
    ((add_nonneg n3 n4).trans n5) n5 ((le_add_of_nonneg_left n3).trans n5)
    (hE.trans (add_le_add_right n2 _)) s1 s2 ?_ cv hg
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add_right ?_ _)) hD)
  exact (abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).le

/-- The bound without multipliers before the raise. -/
private theorem aux_plain {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {q j : ℕ}
    (hk : (2 * (q : ℝ) + 3 * j + 28) * u ≤ 1 / 1024) {b A F : ℝ} {w β : Fin q → ℝ}
    (hβ : ∀ l, |β l| ≤ 1) (hA : 0 ≤ A) (hF : 0 ≤ F) {s₀ : SumTree (Option (Fin q))}
    (hs₀ : s₀.leaves.Perm Finset.univ.toList) {v₀ : ℝ}
    (hv₀ : s₀.IsComputed u η (fun a => a.elim b fun l => -|w l|) v₀) : -- --- CONCL ---
    v₀ ≤ b + (∑ l, w l * β l) + 9 / 8 * ((2 * (q : ℝ) + 3 * j + 28) * u
          * (|b| + (∑ l, |w l|) + A))
        + 5 / 2 * (((q : ℝ) + 1) * (3 * j + 4) * η) + 61 / 16 * ((3 * (q : ℝ) + 16) * η * F) ∧
      |v₀| ≤ 2 * (|b| + (∑ l, |w l|) + A) + 4 * (((q : ℝ) + 1) * (3 * j + 4) * η)
        + 4 * ((3 * (q : ℝ) + 16) * η * F) := by -- --- PROOF ---
  have qu := mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hu
  have ju := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hu
  have jη := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hη
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := aux_shares hη (Nat.cast_nonneg q) (Nat.cast_nonneg j) hF
  have W0 : 0 ≤ ∑ l, |w l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have Y0 := add_nonneg (add_nonneg (abs_nonneg b) W0) hA
  have c0 := SumTree.abs_computed_sub_le_univ hu hη hs₀ hv₀ (by
    simp only [Fintype.card_option, Fintype.card_fin]; push_cast; linarith)
  simp only [Fintype.sum_option, Option.elim, Fintype.card_option, Fintype.card_fin, abs_neg,
    abs_abs, Finset.sum_neg_distrib] at c0
  push_cast at c0
  rw [mul_assoc (1024 / 1023) (2 * ((q : ℝ) + 1) - 1)] at c0
  -- the form is at least minus the sum of its magnitudes
  have hg : -(∑ l, |w l|) ≤ ∑ l, w l * β l := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have h := (abs_mul (w l) (β l)).le.trans (mul_le_of_le_one_right (abs_nonneg _) (hβ l))
    linarith [(abs_le.1 h).1]
  have hX := abs_sub b (∑ l, |w l|)
  rw [abs_of_nonneg W0] at hX
  refine aux_numbers (a₁ := 0) (a₂ := (q + 1) * u) (X := |b| + ∑ l, |w l|) (A := A)
    (T := ∑ l, |w l|) (T' := ∑ l, |w l|) (D := 0) (E := 0) (z₁ := 0)
    (z₂ := (2 * ((q : ℝ) + 1) - 1) * η) hu le_rfl (by linarith) (by linarith) (by linarith) Y0
    (by linarith [abs_nonneg b]) n1 (by linarith) (by linarith) (by linarith) (by positivity)
    (by rw [sub_self, abs_zero]; linarith) (by linarith) (by rwa [sub_zero])
    (by rwa [sub_zero, sub_eq_add_neg b]) (by linarith)


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardMultipliers_le {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {q j : ℕ}
    (hk : (2 * (q : ℝ) + 3 * j + 28) * u ≤ 1 / 1024) {b : ℝ} {w β : Fin q → ℝ}
    {μ s d d' : Fin j → ℝ} {C C' : Fin j → Fin q → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hβ : ∀ l, |β l| ≤ 1)
    (h : ∀ i, ∑ l, C i l * β l ≤ d i) (hs : ∀ i, 0 ≤ s i)
    (hrow : ∀ i, (∑ l, |C' i l - C i l|) + |d' i - d i|
      ≤ 16 * (u * s i) + (10 * (q : ℝ) + 60) * η)
    (hsize : ∀ i, (∑ l, |C' i l|) + |d' i| ≤ 257 / 256 * s i + (10 * (q : ℝ) + 60) * η)
    {st : Fin q → SumTree (Option (Fin j))} {sv sM : SumTree (Option (Fin q ⊕ Fin j))}
    {s₀ : SumTree (Option (Fin q))} (hst : ∀ l, (st l).leaves.Perm Finset.univ.toList)
    (hsv : sv.leaves.Perm Finset.univ.toList) (hsM : sM.leaves.Perm Finset.univ.toList)
    (hs₀ : s₀.leaves.Perm Finset.univ.toList) {t : Fin q → ℝ} {v v₀ M loss r : ℝ}
    (ht : ∀ l, (st l).IsComputed u η (fun a => a.elim (w l) fun i => μ i * C' i l) (t l))
    (hv : sv.IsComputed u η
      (fun a => a.elim b (Sum.elim (fun l => -|t l|) fun i => -(μ i * d' i))) v)
    (hv₀ : s₀.IsComputed u η (fun a => a.elim b fun l => -|w l|) v₀)
    (hM : sM.IsComputed u η
      (fun a => a.elim |b| (Sum.elim (fun l => |w l|) fun i => μ i * s i)) M)
    (hloss : 1023 / 1024 * (2 * ((2 * (q : ℝ) + 3 * j + 28) * u) * M
      + 4 * (((q : ℝ) + 1) * (3 * j + 4) * η) + 4 * ((3 * (q : ℝ) + 16) * η * ∑ i, μ i)) - η
        ≤ loss)
    (hr : |r - (max v v₀ - loss)| ≤ u * |max v v₀ - loss| + η) : -- --- CONCL ---
    r ≤ b + ∑ l, w l * β l := by -- --- PROOF ---
  have qu := mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hu
  have ju := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hu
  have F0 : 0 ≤ ∑ i, μ i := Finset.sum_nonneg fun i _ => hμ i
  obtain ⟨n1, -, n3, n4, n5, n6⟩ := aux_shares hη (Nat.cast_nonneg q) (Nat.cast_nonneg j) F0
  have W0 : 0 ≤ ∑ l, |w l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have A0 : 0 ≤ ∑ i, μ i * s i := Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (hs i)
  have Y0 := add_nonneg (add_nonneg (abs_nonneg b) W0) A0
  -- the bound at the multipliers
  have h1 := aux_bound (g := b + ∑ l, w l * β l) hu hη hk hμ hs hrow hsize hst hsv ht hv (by
    linarith [aux_duality (w := w) (d' := d') (C' := C') hμ hβ h])
  -- the bound without them
  have h2 := aux_plain hu hη hk hβ A0 F0 hs₀ hv₀
  -- the computed sizes
  have cM := SumTree.abs_computed_sub_le_univ hu hη hsM hM (by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]; push_cast; linarith)
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Option.elim, Sum.elim_inl, Sum.elim_inr,
    Fintype.card_option, Fintype.card_sum, Fintype.card_fin, abs_abs, abs_mul,
    abs_of_nonneg (hμ _), abs_of_nonneg (hs _)] at cM
  push_cast at cM
  rw [mul_assoc (1024 / 1023) (2 * ((q : ℝ) + j + 1) - 1), ← add_assoc] at cM
  have k1 := mul_le_mul_of_nonneg_right (by linarith : ((q : ℝ) + j + 1) * u ≤ 1 / 1024) Y0
  refine aux_final hu hη (by linarith) hk Y0 n1 n6 ?_ (max_le h1.1 h2.1) ?_ hloss hr
  · linarith [(abs_le.1 cM).1]
  · rcases max_choice v v₀ with hm | hm <;> rw [hm]
    exacts [h1.2, h2.2]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
