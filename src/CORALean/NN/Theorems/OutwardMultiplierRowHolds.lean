module

public import CORALean.Global.Float.SumTreeErrorUniv

@[expose] public section

/-!
# A computed row of a ReLU's split differs from the exact one by a few roundings

A row that a split or a face of a ReLU gives is `a G + g G₂ ≤ d` with the generators of the neuron's
input and output, and `d` sums their centers and radii and the offset of the chord. The slopes are
0, 1 or the slope `σ` of the chord. Computed to nearest, the row differs from the exact one by a few
roundings of its size, as the bound with multipliers (`outwardMultipliers_le`) asks for.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `q` – number of generators
* `σ` – slope of the chord
* `a` – factor of the input's generators
* `g` – factor of the output's generators
* `k₁` – factor of the input's center
* `k₂` – factor of the input's radius
* `k₃` – factor of the output's center
* `k₄` – factor of the output's radius
* `c` – center of the input
* `ρ` – radius of the input
* `m` – size of the input's bounds
* `c₂` – center of the output
* `ρ₂` – radius of the output
* `o` – exact offset of the chord, or 0
* `o'` – computed offset of the chord
* `s` – computed size of the row
* `d'` – computed offset of the row
* `G` – generators of the input
* `G₂` – generators of the output
* `C'` – computed entries of the row
* `t` – orders of the entries
* `t₀` – order of the offset

## Hypotheses
* `hu` – the relative error is not negative
* `hu1` – the relative error is small
* `hη` – the absolute error is not negative
* `hσ` – the slope is not negative
* `ha` – the factor is at most the slope of the chord plus 1
* `hg` – the factor is at most 1
* `hk₁` – the factor is at most the slope of the chord plus 1
* `hk₂` – the factor is at most the slope of the chord plus 1
* `hk₃` – the factor is at most 1
* `hk₄` – the factor is at most 1
* `hρ` – the input's radius is not negative
* `hρ₂` – the output's radius is not negative
* `hm` – the size of the bounds is not negative
* `ho` – the chord's offset is at most of the size of the bounds
* `ho'` – it is computed with a few roundings
* `hs` – the computed size is hardly below the exact one (`outwardMultiplierSize_ge`)
* `ht` – an entry sums its two products
* `ht₀` – the offset sums its five terms
* `hC` – the entries are computed
* `hd` – the offset is computed

## Conclusion
* the row differs from the exact one by a few roundings of its size, and is hardly larger
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of the row: two terms, rounded, and their sum. -/
private theorem aux_entry {u η p r e : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 28672) (hη : 0 ≤ η)
    {s : SumTree (Fin 2)} (hs : s.leaves.Perm [0, 1])
    (h : s.IsComputed u η ![p, r] e) : -- --- CONCL ---
    |e - (p + r)| ≤ 1024 / 1023 * (2 * u) * (|p| + |r|)
      + 1024 / 1023 * 3 * η := by -- --- PROOF ---
  have key := SumTree.abs_computed_sub_le_linear (k := 2) hu hη (by push_cast; linarith) h
    hs.length_eq.le
  rw [(hs.map _).sum_eq, (hs.map _).sum_eq] at key
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at key ⊢
  linarith

/-- The errors against the sizes. -/
private theorem aux_row {u η q S s X P Ec Ed Sc Sd H : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 28672)
    (hη : 0 ≤ η) (hq : 0 ≤ q) (hX : 0 ≤ X) (hP : 0 ≤ P) (hH : 0 ≤ H) (hS : X + P + H ≤ S)
    (hs : 1021 / 1024 * S - (33 / 5 * q + 20) * η ≤ s)
    (hEc : Ec ≤ 1024 / 1023 * (2 * u) * X + 1024 / 1023 * 3 * (q * η))
    (hEd : Ed ≤ 1024 / 1023 * (5 * u) * (P + (H + 4 * (u * H) + 4 * η)) + 1024 / 1023 * 9 * η
      + (4 * (u * H) + 4 * η))
    (hSc : Sc ≤ X + Ec) (hSd : Sd ≤ P + H + Ed) : -- --- CONCL ---
    Ec + Ed ≤ 16 * (u * s) + (10 * q + 60) * η ∧
      Sc + Sd ≤ 257 / 256 * s + (10 * q + 60) * η := by -- --- PROOF ---
  have hS0 : 0 ≤ S := by linarith
  have qη := mul_nonneg hq hη
  have uX := mul_nonneg hu hX
  have uP := mul_nonneg hu hP
  have uH := mul_nonneg hu hH
  have u2 := mul_le_mul_of_nonneg_right hu1 uH
  have u3 := mul_le_mul_of_nonneg_right hu1 hη
  -- all in the unit `u S`
  have h1 := mul_le_mul_of_nonneg_left hS hu
  have h2 := mul_le_mul_of_nonneg_left hs hu
  have h3 := mul_le_mul_of_nonneg_right hu1 qη
  have h4 := mul_le_mul_of_nonneg_right hu1 hS0
  have h5 : Ec + Ed ≤ 21 / 2 * (u * S) + 301 / 100 * (q * η) + 14 * η := by linarith
  exact ⟨by linarith, by linarith⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardMultiplierRow_holds {u η : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 28672) (hη : 0 ≤ η)
    {q : ℕ} {σ a g k₁ k₂ k₃ k₄ c ρ m c₂ ρ₂ o o' s d' : ℝ} {G G₂ C' : Fin q → ℝ} (hσ : 0 ≤ σ)
    (ha : |a| ≤ 1 + σ) (hg : |g| ≤ 1) (hk₁ : |k₁| ≤ 1 + σ) (hk₂ : |k₂| ≤ 1 + σ) (hk₃ : |k₃| ≤ 1)
    (hk₄ : |k₄| ≤ 1) (hρ : 0 ≤ ρ) (hρ₂ : 0 ≤ ρ₂) (hm : 0 ≤ m) (ho : |o| ≤ (1 + σ) * m)
    (ho' : |o' - o| ≤ 4 * (u * ((1 + σ) * m)) + 4 * η)
    (hs : 1021 / 1024 * ((1 + σ) * ((∑ l, |G l|) + |c| + ρ + m) + ((∑ l, |G₂ l|) + |c₂| + ρ₂))
      - (33 / 5 * (q : ℝ) + 20) * η ≤ s)
    {t : Fin q → SumTree (Fin 2)} {t₀ : SumTree (Fin 5)} (ht : ∀ l, (t l).leaves.Perm [0, 1])
    (ht₀ : t₀.leaves.Perm Finset.univ.toList)
    (hC : ∀ l, (t l).IsComputed u η ![a * G l, g * G₂ l] (C' l))
    (hd : t₀.IsComputed u η ![k₁ * c, k₂ * ρ, k₃ * c₂, k₄ * ρ₂, o'] d') : -- --- CONCL ---
    (∑ l, |C' l - (a * G l + g * G₂ l)|) + |d' - (k₁ * c + k₂ * ρ + k₃ * c₂ + k₄ * ρ₂ + o)|
        ≤ 16 * (u * s) + (10 * (q : ℝ) + 60) * η ∧
      (∑ l, |C' l|) + |d'| ≤ 257 / 256 * s + (10 * (q : ℝ) + 60) * η := by -- --- PROOF ---
  -- the entries
  have h1 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => aux_entry hu hu1 hη (ht l) (hC l)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 : ∑ l, |C' l| ≤ (∑ l, (|a * G l| + |g * G₂ l|))
      + ∑ l, |C' l - (a * G l + g * G₂ l)| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    linarith [abs_sub_abs_le_abs_sub (C' l) (a * G l + g * G₂ l), abs_add_le (a * G l) (g * G₂ l)]
  -- the offset
  have h3 := SumTree.abs_computed_sub_le_univ hu hη ht₀ hd (by
    simp only [Fintype.card_fin]; push_cast; linarith)
  simp only [Fin.sum_univ_five, Fintype.card_fin, Matrix.cons_val] at h3
  push_cast at h3
  have o1 := abs_sub_abs_le_abs_sub o' o
  have h4 : |d' - (k₁ * c + k₂ * ρ + k₃ * c₂ + k₄ * ρ₂ + o)|
      ≤ |d' - (k₁ * c + k₂ * ρ + k₃ * c₂ + k₄ * ρ₂ + o')| + |o' - o| := by
    refine le_of_eq_of_le (congrArg _ ?_) (abs_add_le _ _)
    ring
  have h5 : |d'| ≤ |k₁ * c| + |k₂ * ρ| + |k₃ * c₂| + |k₄ * ρ₂| + |o|
      + |d' - (k₁ * c + k₂ * ρ + k₃ * c₂ + k₄ * ρ₂ + o)| := by
    have p := abs_sub_abs_le_abs_sub d' (k₁ * c + k₂ * ρ + k₃ * c₂ + k₄ * ρ₂ + o)
    have p1 := abs_add_le (k₁ * c + k₂ * ρ + k₃ * c₂ + k₄ * ρ₂) o
    have p2 := abs_add_le (k₁ * c + k₂ * ρ + k₃ * c₂) (k₄ * ρ₂)
    have p3 := abs_add_three (k₁ * c) (k₂ * ρ) (k₃ * c₂)
    linarith
  -- the terms by the sizes
  have b : ∀ {x y z : ℝ}, |x| ≤ y → |x * z| ≤ y * |z| := fun h => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have g1 : ∑ l, (|a * G l| + |g * G₂ l|) ≤ (1 + σ) * (∑ l, |G l|) + ∑ l, |G₂ l| := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    exact add_le_add (Finset.sum_le_sum fun l _ => b ha)
      (Finset.sum_le_sum fun l _ => (b hg).trans (one_mul _).le)
  have g2 := b (z := c) hk₁
  have g3 := b (z := ρ) hk₂
  have g4 := b (z := c₂) hk₃
  have g5 := b (z := ρ₂) hk₄
  rw [abs_of_nonneg hρ] at g3
  rw [abs_of_nonneg hρ₂] at g5
  -- the errors against the sizes
  refine aux_row (P := |k₁ * c| + |k₂ * ρ| + |k₃ * c₂| + |k₄ * ρ₂|) (H := (1 + σ) * m) hu hu1 hη
    (Nat.cast_nonneg q) (Finset.sum_nonneg fun l _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    (by positivity) (by positivity) (by linarith) hs (by linarith) (h4.trans (add_le_add
      (h3.trans ?_) ho')) h2 (h5.trans (by linarith))
  have := mul_le_mul_of_nonneg_left (by linarith : |k₁ * c| + |k₂ * ρ| + |k₃ * c₂| + |k₄ * ρ₂|
    + |o'| ≤ |k₁ * c| + |k₂ * ρ| + |k₃ * c₂| + |k₄ * ρ₂|
      + ((1 + σ) * m + 4 * (u * ((1 + σ) * m)) + 4 * η)) (by positivity : 0 ≤ 1024 / 1023 * (5 * u))
  linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
