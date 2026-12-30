module

public import CORALean.Global.Float.SumTreeComputedLe
public import CORALean.Global.Float.SumTreeErrorLinear
public import CORALean.Global.Float.SumTreeOutwardError
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The stored image of a set under an activation's line holds the exact one

An activation stays within `δ` of the line `a z + o` on the bounds of its input. The set
`{c + G β + p : |β| ≤ 1, |p| ≤ ρ}` goes through the line in floating point; raised by the outward
error of the sizes `|a| m + |o| + δ`, the radius of the stored image holds every value of the
activation: it differs from `c' + G' β`, with the same `β`, by at most `ρ'`. This is one neuron. The
image takes the middle of the computed ends `o - δ` and `o + δ` and the distance to the farther one.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `q` – number of generators
* `a` – slope of the line
* `o` – offset of the line
* `δ` – distance of the activation from the line
* `c` – center
* `ρ` – radius
* `m` – size of the values in the set
* `G` – generators
* `lo` – computed `o - δ`
* `hi` – computed `o + δ`
* `t` – computed `lo + hi`
* `o'` – computed half of `t`, the offset that is applied
* `r₁` – computed `hi - o'`
* `r₂` – computed `o' - lo`; the larger of the two is the distance that is applied
* `sc` – order of the center's sum
* `sρ` – order of the radius' sum
* `sM` – order of the sizes' sum
* `c'` – computed center
* `d` – computed radius before it is raised
* `M` – computed sizes
* `e` – computed error
* `ρ'` – computed raised radius
* `G'` – computed generators
* `β` – factors
* `z` – point of the set
* `y` – value of the activation

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hu1` – the relative error is small
* `hδ` – the distance is not negative
* `hρ` – the radius is not negative
* `hm` – the size bounds the values in the set
* `hlo` – `lo` is rounded
* `hhi` – `hi` is rounded
* `ht` – `t` is rounded
* `ho'` – `o'` is rounded
* `hr₁` – `r₁` is rounded
* `hr₂` – `r₂` is rounded
* `hsc` – the center sums its product and the offset
* `hsρ` – the radius sums its product and the distance
* `hsM` – the sizes sum the product, the offset and the distance
* `hc` – the center is computed
* `hG` – the generators are computed
* `hd` – the radius is computed
* `hM` – the sizes are computed
* `he` – `e` is `2 (k + 4) u M + 4 N η` with `k = q + 6` and `N = 3 q + 6`, up to its own rounding
  and a flush to zero
* `hM0` – the computed sizes are not negative
* `hρ'` – `ρ'` is `d + e`, rounded
* `hβ` – the factors are in `[-1, 1]`
* `hz` – the point is within the radius of `c + G β`
* `hy` – the activation is within the distance of the line

## Conclusion
* the value is within the raised radius of `c' + G' β`
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The rounding of the applied offset, by the size `S` of the line. -/
private theorem aux_middle {u η S lo hi t o' : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 16384) (hη : 0 ≤ η)
    (h1 : |lo| ≤ 9 / 8 * S + η) (h2 : |hi| ≤ 9 / 8 * S + η)
    (ht : |t - (lo + hi)| ≤ u * |lo + hi| + η)
    (ho' : |o' - t / 2| ≤ u * |t / 2| + η) : -- --- CONCL ---
    |o' - (lo + hi) / 2| ≤ 1 / 4096 * S + 2 * η := by -- --- PROOF ---
  have hS := (abs_nonneg _).trans h1
  have uS := mul_le_mul_of_nonneg_right hu1 hS
  have q1 := ht.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add h1 h2)) hu) η)
  -- the computed sum is of the size of the ends
  have h3 : |t| ≤ 5 / 2 * S + 4 * η := by
    have := abs_sub_abs_le_abs_sub t (lo + hi)
    linarith [abs_add_le lo hi]
  have q2 := mul_le_mul_of_nonneg_left h3 hu
  rw [abs_div, abs_two] at ho'
  have q3 := abs_add_le (o' - t / 2) ((t - (lo + hi)) / 2)
  rw [show o' - t / 2 + (t - (lo + hi)) / 2 = o' - (lo + hi) / 2 by ring, abs_div, abs_two] at q3
  have uη := mul_le_mul_of_nonneg_right hu1 hη
  linarith

/-- The roundings of the applied offset and distances, by the size `S` of the line. -/
private theorem aux_roundings {u η o δ S lo hi t o' r₁ r₂ : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 16384)
    (hη : 0 ≤ η) (hS1 : |o - δ| ≤ S) (hS2 : |o + δ| ≤ S) (hlo : |lo - (o - δ)| ≤ u * |o - δ| + η)
    (hhi : |hi - (o + δ)| ≤ u * |o + δ| + η) (ht : |t - (lo + hi)| ≤ u * |lo + hi| + η)
    (ho' : |o' - t / 2| ≤ u * |t / 2| + η) (hr₁ : |r₁ - (hi - o')| ≤ u * |hi - o'| + η)
    (hr₂ : |r₂ - (o' - lo)| ≤ u * |o' - lo| + η) : -- --- CONCL ---
    (|lo - (o - δ)| ≤ u * S + η ∧ |hi - (o + δ)| ≤ u * S + η)
      ∧ |o' - (lo + hi) / 2| ≤ 1 / 4096 * S + 2 * η
      ∧ |r₁ - (hi - o')| ≤ 5 / 2 * (u * S) + 9 / 8 * η
      ∧ |r₂ - (o' - lo)| ≤ 5 / 2 * (u * S) + 9 / 8 * η := by -- --- PROOF ---
  have hS : 0 ≤ S := (abs_nonneg _).trans hS1
  have uS := mul_le_mul_of_nonneg_right hu1 hS
  have uη := mul_le_mul_of_nonneg_right hu1 hη
  -- the ends
  have h1 := hlo.trans (add_le_add_left (mul_le_mul_of_nonneg_left hS1 hu) η)
  have h2 := hhi.trans (add_le_add_left (mul_le_mul_of_nonneg_left hS2 hu) η)
  have b1 : |lo| ≤ 1025 / 1024 * S + η := by linarith [abs_sub_abs_le_abs_sub lo (o - δ)]
  have b2 : |hi| ≤ 1025 / 1024 * S + η := by linarith [abs_sub_abs_le_abs_sub hi (o + δ)]
  -- the middle
  have h3 := aux_middle (S := S) hu hu1 hη (by linarith) (by linarith) ht ho'
  have b3 : |o'| ≤ 5 / 4 * S + 3 * η := by
    have q := abs_sub_abs_le_abs_sub o' ((lo + hi) / 2)
    rw [abs_div, abs_two] at q
    linarith [abs_add_le lo hi]
  -- the distances from it to the ends
  have q1 := mul_le_mul_of_nonneg_left ((abs_sub hi o').trans (add_le_add b2 b3)) hu
  have q2 := mul_le_mul_of_nonneg_left ((abs_sub o' lo).trans (add_le_add b3 b1)) hu
  have uS0 := mul_nonneg hu hS
  exact ⟨⟨h1, h2⟩, h3, hr₁.trans (by linarith), hr₂.trans (by linarith)⟩

/-- What the applied offset and distance miss of the line. -/
private theorem aux_missed {o δ lo hi o' r₁ r₂ x E F : ℝ} (hlo : |lo - (o - δ)| ≤ E)
    (hhi : |hi - (o + δ)| ≤ E) (hr₁ : |r₁ - (hi - o')| ≤ F) (hr₂ : |r₂ - (o' - lo)| ≤ F)
    (hx : |x - o| ≤ δ) : -- --- CONCL ---
    |x - o'| ≤ max r₁ r₂ + (E + F) := by -- --- PROOF ---
  have q1 := abs_le.1 hlo
  have q2 := abs_le.1 hhi
  have q3 := abs_le.1 hr₁
  have q4 := abs_le.1 hr₂
  have q5 := abs_le.1 hx
  have m1 := le_max_left r₁ r₂
  have m2 := le_max_right r₁ r₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The size of the applied offset and distance. -/
private theorem aux_size {o δ S lo hi o' r₁ r₂ E F H : ℝ} (hδ : 0 ≤ δ) (hS1 : |o - δ| ≤ S)
    (hS2 : |o + δ| ≤ S) (hlo : |lo - (o - δ)| ≤ E) (hhi : |hi - (o + δ)| ≤ E)
    (ho' : |o' - (lo + hi) / 2| ≤ H) (hr₁ : |r₁ - (hi - o')| ≤ F)
    (hr₂ : |r₂ - (o' - lo)| ≤ F) : -- --- CONCL ---
    |o'| + |max r₁ r₂| ≤ S + 3 * E + 2 * H + F := by -- --- PROOF ---
  have a1 := abs_le.1 hS1
  have a2 := abs_le.1 hS2
  have q1 := abs_le.1 hlo
  have q2 := abs_le.1 hhi
  have q3 := abs_le.1 ho'
  have q4 := abs_le.1 hr₁
  have q5 := abs_le.1 hr₂
  have F0 := (abs_nonneg _).trans hr₁
  have E0 := (abs_nonneg _).trans hlo
  have H0 := (abs_nonneg _).trans ho'
  -- the offset of either sign with either distance
  have key : ∀ r, (r = r₁ ∨ r = r₂) → |o'| + |r| ≤ S + 3 * E + 2 * H + F := by
    rintro r (rfl | rfl) <;> rcases abs_cases o' with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rcases abs_cases r with ⟨f, -⟩ | ⟨f, -⟩ <;> rw [e, f] <;> linarith
  exact key _ ((max_choice r₁ r₂).imp id id)

/-- The value from the exact line and from the computed one. -/
private theorem aux_value {q : ℕ} {a o δ c ρ z y c' : ℝ} {G G' β : Fin q → ℝ}
    (hβ : ∀ l, |β l| ≤ 1) (hz : |z - (c + ∑ l, G l * β l)| ≤ ρ) (hy : |y -
      (a * z + o)| ≤ δ) : -- --- CONCL ---
    |y - (c' + ∑ l, G' l * β l)|
      ≤ |a| * ρ + δ + (|c' - (a * c + o)| + ∑ l, |G' l - a * G l|) := by -- --- PROOF ---
  have h : y - (c' + ∑ l, G' l * β l) = (y - (a * z + o)) + a * (z - (c + ∑ l, G l * β l))
      + (-(c' - (a * c + o)) + ∑ l, -(G' l - a * G l) * β l) := by
    simp only [neg_mul, sub_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum]
    ring
  -- the factors do not raise the errors of the generators
  have h1 : |∑ l, -(G' l - a * G l) * β l| ≤ ∑ l, |G' l - a * G l| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (hβ l)
  have h2 : |a * (z - (c + ∑ l, G l * β l))| ≤ |a| * ρ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  rw [h]
  refine (abs_add_three _ _ _).trans ?_
  have h3 := abs_add_le (-(c' - (a * c + o))) (∑ l, -(G' l - a * G l) * β l)
  rw [abs_neg] at h3
  linarith

/-- A part `e₁` of the error pays for the rounding of all sums of the image. -/
private theorem aux_sums {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {q : ℕ} (hu1 : u ≤ 1 / 16384)
    {a o δ c ρ m o' δ' : ℝ} {G : Fin q → ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hm : |c| + (∑ l, |G l|) + ρ ≤ m) (hS1 : |o'| + |δ'| ≤ 1025 / 1024 * (|o| + δ) + 9 * η)
    {sc sρ : SumTree (Fin 2)} {sM : SumTree (Fin 3)} (hsc : sc.leaves.Perm [0, 1])
    (hsρ : sρ.leaves.Perm [0, 1]) (hsM : sM.leaves.Perm [0, 1, 2]) {c' d M e₁ : ℝ}
    {G' : Fin q → ℝ} (hc : sc.IsComputed u η ![a * c, o'] c')
    (hG : ∀ l, |G' l - a * G l| ≤ u * |a * G l| + η) (hd : sρ.IsComputed u η ![|a| * ρ, δ'] d)
    (hM : sM.IsComputed u η ![|a| * m, |o|, δ] M) (hM0 : 0 ≤ M)
    (he₁ : 1023 / 1024 * (2 * (((2 : ℕ) : ℝ) + 4) * u * M + 4 * ((3 * q + 5 : ℕ) : ℝ) * η) - η
      ≤ e₁) : -- --- CONCL ---
    |a| * ρ + δ' + (|c' - (a * c + o')| + ∑ l, |G' l - a * G l|)
      ≤ d + e₁ - (u * |d + e₁| + η) := by -- --- PROOF ---
  -- the sums as one family: the center, the radius and the generators
  let x : Option (Option (Fin q)) → Fin 2 → ℝ
    | none => ![a * c, o'] | some none => ![|a| * ρ, δ'] | some (some l) => ![a * G l, 0]
  let s : Option (Option (Fin q)) → SumTree (Fin 2)
    | none => sc | some none => sρ | some (some _) => .leaf 0
  let v : Option (Option (Fin q)) → ℝ | none => c' | some none => d | some (some l) => G' l
  have hv : ∀ i, (s i).IsComputed u η (x i) (v i)
    | none => hc | some none => hd | some (some l) => .leaf (hG l)
  have l1 : sc.leaves.length = 2 := hsc.length_eq
  have l2 : sρ.leaves.length = 2 := hsρ.length_eq
  have l3 : sM.leaves.length = 3 := hsM.length_eq
  have hlen : ∀ i, (s i).leaves.length ≤ 2
    | none => l1.le
    | some none => l2.le
    | some (some l) => by simp only [s, SumTree.leaves, List.length_singleton]; omega
  have hN : ∑ i, (s i).leaves.length ≤ 3 * q + 5 := by
    rw [Fintype.sum_option, Fintype.sum_option]
    simp only [s, l1, l2, SumTree.leaves, List.length_singleton, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  -- the sums of two and of three terms, in any order
  have two : ∀ {t : SumTree (Fin 2)}, t.leaves.Perm [0, 1] → ∀ f : Fin 2 → ℝ,
      (t.leaves.map f).sum = f 0 + f 1 := fun h f => by simp [(h.map f).sum_eq]
  have three : ∀ f : Fin 3 → ℝ, (sM.leaves.map f).sum = f 0 + f 1 + f 2 := fun f => by
    simp [(hsM.map f).sum_eq, add_assoc]
  have hY : (sM.leaves.map ![|a| * m, |o|, δ]).sum = |a| * m + |o| + δ := by
    rw [three]; rfl
  have hm0 : 0 ≤ m := le_trans
    (add_nonneg (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hρ) hm
  have ham : 0 ≤ |a| * m := mul_nonneg (abs_nonneg _) hm0
  have hpos : ∀ i, 0 ≤ (![|a| * m, |o|, δ] : Fin 3 → ℝ) i
    | 0 => ham
    | 1 => abs_nonneg _
    | 2 => hδ
  -- their sizes are bounded by those of the values
  have hNη : 0 ≤ (q : ℝ) * η := by positivity
  have hS : ∑ i, ((s i).leaves.map fun j => |x i j|).sum
      ≤ 1025 / 1024 * (sM.leaves.map ![|a| * m, |o|, δ]).sum + 2 * ((3 * q + 5 : ℕ) : ℝ) * η := by
    rw [hY, Fintype.sum_option, Fintype.sum_option]
    simp only [s, x, two hsc, two hsρ, SumTree.leaves, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul, abs_abs, abs_of_nonneg hρ,
      add_zero, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left hm (abs_nonneg a)
    push_cast
    linarith
  have hS2 : (sρ.leaves.map fun i => |(![|a| * ρ, δ'] : Fin 2 → ℝ) i|).sum
      ≤ 1025 / 1024 * (sM.leaves.map ![|a| * m, |o|, δ]).sum + 2 * ((3 * q + 5 : ℕ) : ℝ) * η := by
    refine le_trans ?_ hS
    rw [Fintype.sum_option, Fintype.sum_option]
    have h1 : ∀ i, 0 ≤ ((s i).leaves.map fun j => |x i j|).sum := fun i =>
      List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨j, -, rfl⟩; positivity)
    have h2 := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => h1 (some (some l))
    linarith [h1 none, le_refl ((s (some none)).leaves.map fun j => |x (some none) j|).sum]
  -- the computed radius is of the size of the computed sizes
  have hdM := SumTree.abs_computed_le_two_mul (N := 3 * q + 5) hu hη hd hM hpos
    (by rw [l2]; push_cast; linarith) (by rw [l3]; push_cast; linarith) (by omega) (by omega) hM0
    hS2
  -- the error pays for the rounding of all sums
  have key := SumTree.add_sum_abs_computed_sub_le (k := 2) (e := e₁)
    (d' := d + e₁ - (u * |d + e₁| + η)) hu hη (by push_cast; linarith) hv hlen hN (by omega) hM hpos
    (by omega) (by omega) hS he₁ hM0 hdM (by
      rw [show d + e₁ - (u * |d + e₁| + η) - (d + e₁) = -(u * |d + e₁| + η) by ring, abs_neg,
        abs_of_nonneg (by positivity)])
  rw [Fintype.sum_option, Fintype.sum_option] at key
  simp only [s, v, x, two hsc, two hsρ, SumTree.leaves, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at key
  have h2 := (abs_le.1 (le_refl |d - (|a| * ρ + δ')|)).1
  linarith

/-- The error beyond the part `e₁` holds a remainder of three roundings. -/
private theorem aux_rest {u η q M S A e e₁ d ρ' : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 16384) (hη : 0 ≤ η)
    (hq : 0 ≤ q) (hS : 0 ≤ S) (hA : 0 ≤ A) (hM0 : 0 ≤ M)
    (hM : A + S - (1024 / 1023 * (3 * u) * (A + S) + 1024 / 1023 * 5 * η) ≤ M)
    (he₁ : e₁ = 1023 / 1024 * (12 * (u * M) + 4 * (3 * q + 5) * η) - η)
    (he : 1023 / 1024 * (2 * (q + 6 + 4) * u * M + 4 * (3 * q + 6) * η) - η ≤ e)
    (hρ' : |ρ' - (d + e)| ≤ u * |d + e| + η) : -- --- CONCL ---
    d + e₁ - (u * |d + e₁| + η) + (4 * (u * S) + 3 * η) ≤ ρ' := by -- --- PROOF ---
  have huM : 0 ≤ u * M := by positivity
  have hqM : 0 ≤ q * (u * M) := by positivity
  -- what is left of the error
  have h1 : 1023 / 1024 * (8 * (u * M) + 4 * η) ≤ e - e₁ := by rw [he₁]; linarith
  have h0 : 0 ≤ e - e₁ := le_trans (by positivity) h1
  -- the sizes hold those of the line
  have p1 := mul_le_mul_of_nonneg_right hu1 (add_nonneg hA hS)
  have h2 : 3 / 4 * S ≤ M + 6 * η := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hu
  have h4 := mul_le_mul_of_nonneg_right hu1 hη
  -- its own rounding
  have h5 : u * |d + e| ≤ u * |d + e₁| + u * (e - e₁) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hu
    have := abs_add_le (d + e₁) (e - e₁)
    rwa [show d + e₁ + (e - e₁) = d + e by ring, abs_of_nonneg h0] at this
  have h6 := mul_le_mul_of_nonneg_right hu1 h0
  linarith [(abs_le.1 hρ').1]


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardLine_holds {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {q : ℕ}
    (hu1 : u ≤ 1 / 16384) {a o δ c ρ m : ℝ} {G : Fin q → ℝ} (hδ : 0 ≤ δ)
    (hρ : 0 ≤ ρ) (hm : |c| + (∑ l, |G l|) + ρ ≤ m) {lo hi t o' r₁ r₂ : ℝ}
    (hlo : |lo - (o - δ)| ≤ u * |o - δ| + η) (hhi : |hi - (o + δ)| ≤ u * |o + δ| + η)
    (ht : |t - (lo + hi)| ≤ u * |lo + hi| + η) (ho' : |o' - t / 2| ≤ u * |t / 2| + η)
    (hr₁ : |r₁ - (hi - o')| ≤ u * |hi - o'| + η) (hr₂ : |r₂ - (o' - lo)| ≤ u * |o' - lo| + η)
    {sc sρ : SumTree (Fin 2)} {sM : SumTree (Fin 3)} (hsc : sc.leaves.Perm [0, 1])
    (hsρ : sρ.leaves.Perm [0, 1]) (hsM : sM.leaves.Perm [0, 1, 2]) {c' d M e ρ' : ℝ}
    {G' : Fin q → ℝ} (hc : sc.IsComputed u η ![a * c, o'] c')
    (hG : ∀ l, |G' l - a * G l| ≤ u * |a * G l| + η)
    (hd : sρ.IsComputed u η ![|a| * ρ, max r₁ r₂] d) (hM : sM.IsComputed u η ![|a| * m, |o|, δ] M)
    (he : 1023 / 1024 * (2 * (((q + 6 : ℕ) : ℝ) + 4) * u * M + 4 * ((3 * q + 6 : ℕ) : ℝ) * η) - η
      ≤ e) (hM0 : 0 ≤ M) (hρ' : |ρ' - (d + e)| ≤ u * |d + e| + η) {β : Fin q → ℝ}
    (hβ : ∀ l, |β l| ≤ 1) {z y : ℝ} (hz : |z - (c + ∑ l, G l * β l)| ≤ ρ)
    (hy : |y -
      (a * z + o)| ≤ δ) : -- --- CONCL ---
    |y - (c' + ∑ l, G' l * β l)| ≤ ρ' := by -- --- PROOF ---
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  push_cast at he
  -- the applied offset and distance
  have so := abs_le.1 (le_refl |o|)
  have s1 : |o - δ| ≤ |o| + δ := abs_le.2 ⟨by linarith, by linarith⟩
  have s2 : |o + δ| ≤ |o| + δ := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := aux_roundings hu hu1 hη s1 s2 hlo hhi ht ho' hr₁ hr₂
  have hcov := aux_missed (x := y - a * z) b1 b2 b4 b5
    (by rwa [show y - a * z - o = y - (a * z + o) by ring])
  have hS1 := aux_size hδ s1 s2 b1 b2 b3 b4 b5
  have uS := mul_le_mul_of_nonneg_right hu1 ((abs_nonneg _).trans s1)
  rw [show y - a * z - o' = y - (a * z + o') by ring] at hcov
  set δ' := max r₁ r₂
  -- a part of the error pays for the rounding of all sums
  have key := aux_sums (o := o) hu hη hu1 hδ hρ hm (δ' := δ') (by linarith) hsc hsρ hsM hc hG hd hM
    hM0 le_rfl
  push_cast at key
  set e₁ := 1023 / 1024 * (2 * (2 + 4) * u * M + 4 * (3 * q + 5) * η) - η with he₁
  have l3 : sM.leaves.length = 3 := hsM.length_eq
  have hm0 : 0 ≤ m := le_trans
    (add_nonneg (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hρ) hm
  have ham : 0 ≤ |a| * m := mul_nonneg (abs_nonneg _) hm0
  have hpos : ∀ i, 0 ≤ (![|a| * m, |o|, δ] : Fin 3 → ℝ) i
    | 0 => ham
    | 1 => abs_nonneg _
    | 2 => hδ
  have hY : (sM.leaves.map ![|a| * m, |o|, δ]).sum = |a| * m + |o| + δ := by
    simp [(hsM.map _).sum_eq, add_assoc]
  -- the rest pays for what the applied line misses
  have hMY := (abs_le.1 (SumTree.abs_computed_sub_le_linear (k := 3) hu hη
    (by push_cast; linarith) hM l3.le)).1
  rw [show (sM.leaves.map fun i => |(![|a| * m, |o|, δ] : Fin 3 → ℝ) i|) =
    sM.leaves.map ![|a| * m, |o|, δ] from List.map_congr_left fun i _ => abs_of_nonneg (hpos i),
    hY] at hMY
  have rest := aux_rest (e := e) (e₁ := e₁) (d := d) (ρ' := ρ') (S := |o| + δ) (A := |a| * m)
    hu hu1 hη q0 (by positivity) ham hM0 (by push_cast at hMY; linarith)
    (by rw [he₁]; ring) he hρ'
  have h1 := aux_value (c' := c') (G' := G') hβ hz hcov
  have h2 : 0 ≤ u * (|o| + δ) := by positivity
  linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
