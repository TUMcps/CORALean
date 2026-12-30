module

public import CORALean.Global.Float.SumTreeErrorUniv

@[expose] public section

/-!
# The computed size of a split's row is hardly below the exact one

The size of a row is `(1 + σ) Σ f + Σ g`: what the slope `σ` of the chord multiplies (generators,
center, radius and bounds of the input) and the rest (those of the output). Computed to
nearest, in any order, it loses little. `outwardMultiplierRow_holds` asks for this.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `q` – number of generators
* `σ` – slope of the chord
* `f` – sizes of the input
* `g` – sizes of the output
* `p` – computed `1 + σ`
* `i` – computed sum of the input's sizes
* `r` – computed product of the two
* `s` – computed size
* `tf` – order of the input's sizes
* `tg` – order of the last sum

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hηu` – the absolute error is at most the relative one
* `hk` – there are few enough generators
* `hσ` – the slope is not negative
* `hσ1` – the slope is hardly above 1
* `hf` – the input's sizes are not negative
* `hg` – the output's sizes are not negative
* `htf` – the input's sum has every term once
* `htg` – the last sum has every term once
* `hp` – `p` is rounded
* `hi` – `i` is computed
* `hr` – `r` is rounded
* `hs` – `s` is computed

## Conclusion
* the computed size is at least the exact one, up to a small share and a few flushes to zero
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A computed sum of a number that is at least `L - m` and of `J` loses little. -/
private theorem aux_lower {δ Δ m L J z v e : ℝ} (hδ : 0 ≤ δ) (hΔ : δ ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hm : 0 ≤ m) (hL : 0 ≤ L) (hJ : 0 ≤ J) (hz : L - m ≤ z)
    (h : |v - (z + J)| ≤ δ * (|z| + J) + e) : -- --- CONCL ---
    (1 - Δ) * (L + J) - (1 + 2 * Δ) * m - e ≤ v := by -- --- PROOF ---
  have h1 : |z| ≤ z + 2 * m := by
    rcases abs_cases z with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hδ
  have h3 := mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ 1 - δ)
  have h4 := mul_le_mul_of_nonneg_right hΔ (add_nonneg hL hJ)
  have h5 := mul_le_mul_of_nonneg_right hΔ hm
  have h6 := mul_nonneg hδ hm
  linarith [(abs_le.1 h).1]

/-- The product of the computed factor and the computed size of the input. -/
private theorem aux_product {u η σ I E p i : ℝ} (hu1 : u ≤ 1 / 28672) (hηu : η ≤ u) (hσ : 0 ≤ σ)
    (hσ1 : σ ≤ 5 / 4) (hI : 0 ≤ I) (hE : 0 ≤ E) (hp : |p - (1 + σ)| ≤ u * |1 + σ| + η)
    (hi : 2045 / 2046 * I - E ≤ i) : -- --- CONCL ---
    4089 / 4096 * ((1 + σ) * I) - 113 / 50 * E ≤ p * i := by -- --- PROOF ---
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 + σ)] at hp
  have h1 := mul_le_mul_of_nonneg_right hu1 (by linarith : 0 ≤ 1 + σ)
  have p1 : 14334 / 14336 * (1 + σ) ≤ p := by linarith [(abs_le.1 hp).1]
  have p2 : p ≤ 113 / 50 := by linarith [(abs_le.1 hp).2]
  have h2 := mul_le_mul_of_nonneg_left hi (by linarith : 0 ≤ p)
  have h3 := mul_le_mul_of_nonneg_right p1 hI
  have h4 := mul_le_mul_of_nonneg_right p2 hE
  have h5 : 0 ≤ (1 + σ) * I := by positivity
  linarith

/-- The computed size of what the slope multiplies. -/
private theorem aux_image {u η σ I E p i r : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 28672)
    (hηu : η ≤ u) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 5 / 4) (hI : 0 ≤ I) (hE : 0 ≤ E)
    (hp : |p - (1 + σ)| ≤ u * |1 + σ| + η) (hi : 2045 / 2046 * I - E ≤ i)
    (hr : |r - p * i| ≤ u * |p * i| + η) : -- --- CONCL ---
    511 / 512 * ((1 + σ) * I) - (227 / 100 * E + η) ≤ r := by -- --- PROOF ---
  have L0 : 0 ≤ (1 + σ) * I := by positivity
  have h := aux_lower (J := 0) (v := r) (e := η) hu hu1 (by norm_num) (by positivity)
    (by positivity) le_rfl (aux_product hu1 hηu hσ hσ1 hI hE hp hi) (by rwa [add_zero, add_zero])
  linarith

/-- The computed sizes against the exact ones, in numbers. -/
private theorem aux_size {u η q σ I J p i r s : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hηu : η ≤ u)
    (hq : 0 ≤ q) (hk : (2 * q + 28) * u ≤ 1 / 1024) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 5 / 4) (hI : 0 ≤ I)
    (hJ : 0 ≤ J) (hp : |p - (1 + σ)| ≤ u * |1 + σ| + η)
    (hi : |i - I| ≤ 1024 / 1023 * ((q + 3) * u) * I + 1024 / 1023 * (2 * q + 5) * η)
    (hr : |r - p * i| ≤ u * |p * i| + η)
    (hs : |s - (r + J)| ≤ 1024 / 1023 * ((q + 3) * u) * (|r| + J)
      + 1024 / 1023 * (2 * q + 5) * η) : -- --- CONCL ---
    1021 / 1024 * ((1 + σ) * I + J) - (33 / 5 * q + 20) * η ≤ s := by -- --- PROOF ---
  have qu := mul_nonneg hq hu
  have d0 : 0 ≤ 1024 / 1023 * ((q + 3) * u) := by positivity
  have d1 : 1024 / 1023 * ((q + 3) * u) ≤ 1 / 2046 := by linarith
  have E0 : 0 ≤ 1024 / 1023 * (2 * q + 5) * η := by positivity
  have i1 := mul_le_mul_of_nonneg_right d1 hI
  have r1 := aux_image hu (by linarith) hηu hσ hσ1 hI E0 hp (by linarith [(abs_le.1 hi).1]) hr
  have s1 := aux_lower d0 d1 (by norm_num) (by positivity) (by positivity) hJ r1 hs
  have L0 : 0 ≤ (1 + σ) * I := by positivity
  have qη := mul_nonneg hq hη
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardMultiplierSize_ge {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hηu : η ≤ u) {q : ℕ}
    (hk : (2 * (q : ℝ) + 28) * u ≤ 1 / 1024) {σ : ℝ} (hσ : 0 ≤ σ) (hσ1 : σ ≤ 5 / 4)
    {f : Option (Option (Option (Fin q))) → ℝ} {g : Option (Option (Fin q)) → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) {p i r s : ℝ}
    {tf tg : SumTree (Option (Option (Option (Fin q))))} (htf : tf.leaves.Perm Finset.univ.toList)
    (htg : tg.leaves.Perm Finset.univ.toList) (hp : |p - (1 + σ)| ≤ u * |1 + σ| + η)
    (hi : tf.IsComputed u η f i) (hr : |r - p * i| ≤ u * |p * i| + η)
    (hs : tg.IsComputed u η (fun a => a.elim r g) s) : -- --- CONCL ---
    1021 / 1024 * ((1 + σ) * (∑ a, f a) + ∑ a, g a) - (33 / 5 * (q : ℝ) + 20) * η
      ≤ s := by -- --- PROOF ---
  have qu := mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hu
  have hc : (Fintype.card (Option (Option (Option (Fin q)))) : ℝ) = q + 3 := by
    simp only [Fintype.card_option, Fintype.card_fin]; push_cast; ring
  have h1 := SumTree.abs_computed_sub_le_univ hu hη htf hi (by rw [hc]; linarith)
  have h2 := SumTree.abs_computed_sub_le_univ hu hη htg hs (by rw [hc]; linarith)
  rw [hc, show 2 * ((q : ℝ) + 3) - 1 = 2 * q + 5 by ring] at h1 h2
  rw [Finset.sum_congr rfl fun a _ => abs_of_nonneg (hf a)] at h1
  have e1 : ∑ a : Option (Option (Option (Fin q))), a.elim r g = r + ∑ a, g a :=
    Fintype.sum_option _
  have e2 : ∑ a : Option (Option (Option (Fin q))), |a.elim r g| = |r| + ∑ a, g a :=
    (Fintype.sum_option _).trans (congrArg _ (Finset.sum_congr rfl fun a _ => abs_of_nonneg (hg a)))
  rw [e1, e2] at h2
  exact aux_size hu hη hηu (Nat.cast_nonneg q) hk hσ hσ1 (Finset.sum_nonneg fun a _ => hf a)
    (Finset.sum_nonneg fun a _ => hg a) hp h1 hr h2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
