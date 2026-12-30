module

public import CORALean.Global.Float.SumTreeErrorUniv

@[expose] public section

/-!
# A side that the computed test calls empty has no factors

A node of the search on affine forms puts a neuron's input `z = A e + c + δ`, `|δ| ≤ w`, on a side:
`sg z ≤ 0` and the root's bound on that side, `l ≤ z` where the neuron is inactive (`sg = 1`) and
`z ≤ up` where it is active (`sg = -1`). No factor satisfies both where `sg c`, or the computed
`l - c` or `c - up`, is above the computed reach: the 1-norm of the row, `w` and the rounding of the
comparison, computed to nearest and raised.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `n` – number of factors
* `A` – row of the neuron's input
* `c` – center of the input
* `l` – lower bound of the input
* `up` – upper bound of the input
* `w` – distance of the input from its form
* `sg` – sign of the side
* `β` – exact offset of the root's bound
* `b` – computed offset
* `sa` – order of the 1-norm
* `sm` – order of the sizes
* `a` – computed 1-norm
* `M` – computed sum of the sizes
* `e₁` – computed rounding of the comparison
* `g` – computed sum of the 1-norm and the distance
* `S` – computed sum of it and the rounding
* `e₂` – computed error of the two additions
* `R` – computed reach

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hk` – there are few enough factors for the formula
* `hw` – the distance is not negative
* `hsg` – the side is inactive or active, with its root bound
* `hb` – the offset is computed
* `hsa` – `sa` adds every factor once
* `hsm` – `sm` adds the three sizes once
* `ha` – the 1-norm is computed
* `hM` – the sizes are computed
* `he₁` – `e₁` is `2 (n + 7) u M + 12 η`, up to its own rounding and a flush to zero
* `hg` – `g` is rounded
* `hS` – `S` is rounded
* `he₂` – `e₂` is `2 (n + 8) u S + 4 (n + 4) η`, up to its own rounding and a flush to zero
* `hR` – `R` is rounded
* `h` – the computed test says empty

## Conclusion
* no factors in the box and no error within the distance satisfy the side
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A row on factors in the box is at most its 1-norm. -/
private theorem aux_row {n : ℕ} {A e : Fin n → ℝ} {δ w : ℝ} (he : ∀ l, |e l| ≤ 1)
    (hδ : |δ| ≤ w) :
    |(∑ l, A l * e l) + δ| ≤ (∑ l, |A l|) + w := by
  refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hδ)
  refine Finset.sum_le_sum fun l _ => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (he l)

/-- The computed 1-norm with the distance, and their computed sum. -/
private theorem aux_first {u η N a P w g : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (u0 : u ≤ 1 / 9216)
    (hN : 1 ≤ N) (Nu : N * u ≤ 1 / 1024) (hw : 0 ≤ w) (hP : 0 ≤ P)
    (ha : |a - P| ≤ 1024 / 1023 * (N * u) * P + 1024 / 1023 * (2 * N - 1) * η)
    (hg : |g - (a + w)| ≤ u * |a + w| + η) : -- --- CONCL ---
    (P + w) - 5 / 4 * ((N + 2) * (u * (P + w))) - (3 * N + 2) * η ≤ g ∧
      |g| ≤ 2 * (P + w) + 4 * (N * η) + η := by -- --- PROOF ---
  have NuP := mul_le_mul_of_nonneg_right Nu hP
  have Nuη := mul_le_mul_of_nonneg_right Nu hη
  have Nη := mul_le_mul_of_nonneg_right hN hη
  have uP := mul_nonneg hu hP
  have uw := mul_nonneg hu hw
  have NuP0 := mul_nonneg (by linarith only [hN] : 0 ≤ N) uP
  have Nuw0 := mul_nonneg (by linarith only [hN] : 0 ≤ N) uw
  -- the computed 1-norm from both sides
  have a0 := abs_le.1 ha
  have alo : P - 1024 / 1023 * (N * (u * P)) - 201 / 100 * (N * η) ≤ a := by
    linarith only [a0.1, Nη, hη]
  have ahi : a ≤ 101 / 100 * P + 201 / 100 * (N * η) := by linarith only [a0.2, NuP, Nη, hη, hP]
  have alow : -(3 * (N * η)) ≤ a := by
    have : N * (u * P) ≤ 1 / 1024 * P := by linarith only [NuP]
    linarith only [alo, this, hP, Nη, hη]
  -- the size of the exact sum
  have hab : |a + w| ≤ 101 / 100 * (P + w) + 3 * (N * η) :=
    abs_le.2 ⟨by linarith only [alow, hP, hw], by linarith only [ahi, hw, Nη, hη]⟩
  have g0 := abs_le.1 hg
  have k := mul_le_mul_of_nonneg_left hab hu
  have m : u * (N * η) ≤ 1 / 9216 * (N * η) :=
    mul_le_mul_of_nonneg_right u0 (by linarith only [Nη, hη])
  have uB : u * (P + w) ≤ 1 / 9216 * (P + w) :=
    mul_le_mul_of_nonneg_right u0 (by linarith only [hP, hw])
  -- the sum from below
  have s : -(3 * (N * (u * η))) ≤ u * (a + w) := by
    have h := mul_le_mul_of_nonneg_left (show -(3 * (N * η)) ≤ a + w by
      linarith only [alow, hw]) hu
    linarith only [h]
  constructor
  · have h1 : u * |a + w| ≤ 101 / 100 * (u * (P + w)) + 3 * (u * (N * η)) := by linarith only [k]
    have h2 : (P + w) - 1024 / 1023 * (N * (u * P)) - 201 / 100 * (N * η) ≤ a + w := by
      linarith only [alo]
    have h3 : 1024 / 1023 * (N * (u * P)) ≤ 5 / 4 * (N * (u * (P + w))) := by
      have h4 : N * (u * P) ≤ N * (u * (P + w)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hw]) hu)
          (by linarith only [hN])
      linarith only [h4, NuP0]
    linarith only [g0.1, h1, h2, h3, m, uB, Nη, hη, uP, uw, NuP0, Nuw0]
  · have h := abs_le.1 (le_refl |a + w|)
    exact abs_le.2 ⟨by linarith only [g0.1, k, m, uB, hab, h.1, h.2, Nη, hη, hP, hw],
      by linarith only [g0.2, k, m, uB, hab, h.1, h.2, Nη, hη, hP, hw]⟩

/-- The first rounding added to the sum. -/
private theorem aux_second {u η N B Y M g S e₁ : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (u0 : u ≤ 1 / 9216) (hN : 1 ≤ N) (Nu : (N + 8) * u ≤ 1 / 1024) (hB : 0 ≤ B) (hY : 0 ≤ Y)
    (hM : 1022 / 1024 * Y - 6 * η ≤ M)
    (he₁ : 1023 / 1024 * (2 * (N + 7) * u * M + 4 * 3 * η) - η ≤ e₁)
    (hg : B - 5 / 4 * ((N + 2) * (u * B)) - (3 * N + 2) * η ≤ g)
    (hga : |g| ≤ 2 * B + 4 * (N * η) + η) (hS : |S - (g + e₁)|
      ≤ u * |g + e₁| + η) : -- --- CONCL ---
    B - 5 / 4 * ((N + 4) * (u * B)) + 13 * (u * Y)
      - (3 * N + 4) * η ≤ S := by -- --- PROOF ---
  have uη := mul_le_mul_of_nonneg_right u0 hη
  have uB := mul_nonneg hu hB
  have uY := mul_nonneg hu hY
  have Nη := mul_le_mul_of_nonneg_right hN hη
  have k1 := mul_le_mul_of_nonneg_left hM (mul_nonneg (by linarith only [hN] : 0 ≤ N + 7) hu)
  have k2 := mul_le_mul_of_nonneg_right Nu hη
  have k3 := mul_nonneg (by linarith only [hN] : 0 ≤ N - 1) uY
  have e1 : 139 / 10 * (u * Y) + 10 * η ≤ e₁ := by
    linarith only [he₁, k1, k2, k3, hη, uY, uη, mul_nonneg hu hη]
  have e0 : 0 ≤ e₁ := by linarith only [e1, uY, hη]
  have k5 := mul_le_mul_of_nonneg_left ((abs_add_le g e₁).trans
    (add_le_add_right (abs_of_nonneg e0).le _)) hu
  have k6 := mul_le_mul_of_nonneg_left hga hu
  have k7 := mul_le_mul_of_nonneg_right u0 e0
  have m : u * (N * η) ≤ 1 / 9216 * (N * η) :=
    mul_le_mul_of_nonneg_right u0 (by linarith only [Nη, hη])
  linarith only [(abs_le.1 hS).1, hg, e1, k2, k5, k6, k7, m, uη, e0, uY, uB, Nη, hη,
    mul_nonneg hu hη]

/-- The two additions of the raise, from below, at a lower bound of the sum. -/
private theorem aux_raise {u η N L S e₂ R : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (u0 : u ≤ 1 / 9216)
    (hN : 1 ≤ N) (Nu : (N + 8) * u ≤ 1 / 1024) (hS : L ≤ S) (L0 : -((3 * N + 4) * η) ≤ L)
    (he₂ : 1023 / 1024 * (2 * (N + 8) * u * S + 4 * (N + 4) * η) - η ≤ e₂)
    (hR : |R - (S + e₂)| ≤ u * |S + e₂| + η) : -- --- CONCL ---
    (1 - u) * (L + 1023 / 1024 * (2 * (N + 8) * u) * L
      + 1023 / 1024 * (4 * (N + 4) * η) - η) - η ≤ R := by -- --- PROOF ---
  have Nη := mul_le_mul_of_nonneg_right hN hη
  have c0 : 0 ≤ 1 + 1023 / 1024 * (2 * (N + 8) * u) := by
    have := mul_nonneg (by linarith only [hN] : 0 ≤ N + 8) hu
    linarith only [this]
  have m := mul_le_mul_of_nonneg_left hS c0
  have T : L + 1023 / 1024 * (2 * (N + 8) * u) * L + 1023 / 1024 * (4 * (N + 4) * η) - η
      ≤ S + e₂ := by linarith only [m, he₂]
  have L1 := mul_le_mul_of_nonneg_left L0 (mul_nonneg (by linarith only [hN] : 0 ≤ N + 8) hu)
  have L2 := mul_le_mul_of_nonneg_right Nu
    (mul_nonneg (by linarith only [hN] : 0 ≤ 3 * N + 4) hη)
  have T0 : 0 ≤ S + e₂ := by linarith only [T, L0, L1, L2, Nη, hη, hN, mul_nonneg hu hη]
  rw [abs_of_nonneg T0] at hR
  have m2 := mul_le_mul_of_nonneg_left T (by linarith only [u0] : 0 ≤ 1 - u)
  linarith only [(abs_le.1 hR).1, m2]

/-- What the raise gains against a sum that is not below its absolute errors. -/
private theorem aux_gain {u η N L : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hN : 1 ≤ N)
    (Nu : (N + 8) * u ≤ 1 / 1024) (L0 : -((3 * N + 4) * η) ≤ L) : -- --- CONCL ---
    L + (3 / 2 * N + 8) * (u * L) ≤ (1 - u) * (L + 1023 / 1024 * (2 * (N + 8) * u) * L)
      + (N + 8) * (u * (3 * N + 4) * η) := by -- --- PROOF ---
  have c : 0 ≤ (1 - u) * (1023 / 1024 * (2 * (N + 8))) - 1 - (3 / 2 * N + 8) := by
    linarith only [Nu, hN]
  have c' : (1 - u) * (1023 / 1024 * (2 * (N + 8))) - 1 - (3 / 2 * N + 8) ≤ N + 8 := by
    have := mul_nonneg hu (by linarith only [hN] : 0 ≤ N + 8)
    linarith only [this, hN]
  have p := mul_le_mul_of_nonneg_left L0 (mul_nonneg c hu)
  have q := mul_le_mul_of_nonneg_right c'
    (mul_nonneg (mul_nonneg hu (by linarith only [hN] : 0 ≤ 3 * N + 4)) hη)
  linarith only [p, q]
/-- The gain covers what the sum has lost. -/
private theorem aux_cover {u η N B Y L : ℝ} (hu : 0 ≤ u) (hN : 1 ≤ N)
    (Nu : (N + 8) * u ≤ 1 / 1024) (hB : 0 ≤ B) (hY : 0 ≤ Y)
    (hL : L = B - 5 / 4 * ((N + 4) * (u * B)) + 13 * (u * Y)
      - (3 * N + 4) * η) : -- --- CONCL ---
    B + u * Y - (3 * N + 4) * η - (3 / 2 * N + 8) * (u * (3 * N + 4) * η)
      ≤ L + (3 / 2 * N + 8) * (u * L) := by -- --- PROOF ---
  have uB := mul_nonneg hu hB
  have uY := mul_nonneg hu hY
  have a : (3 / 2 * N + 8) * (u * (5 / 4 * ((N + 4) * (u * B))))
      ≤ 1 / 50 * ((N + 4) * (u * B)) := by
    have h1 := mul_le_mul_of_nonneg_right
      (by linarith only [Nu, hu, hN] : (3 / 2 * N + 8) * u ≤ 3 / 256)
      (mul_nonneg (by linarith only [hN] : 0 ≤ N + 4) uB)
    have h2 := mul_nonneg (by linarith only [hN] : 0 ≤ N + 4) uB
    linarith only [h1, h2]
  have b := mul_nonneg (mul_nonneg hu (by linarith only [hN] : 0 ≤ 3 / 2 * N + 8)) uY
  have c := mul_nonneg (by linarith only [hN] : 0 ≤ N) uB
  rw [hL]
  linarith only [a, b, c, uB, uY]
/-- The reach is at least the 1-norm, the distance and the rounding of the comparison. -/
private theorem aux_reach {u η N B Y S e₂ R : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hN : 1 ≤ N) (hk : (N + 8) * u ≤ 1 / 1024) (hB : 0 ≤ B) (hY : 0 ≤ Y)
    (hS : B - 5 / 4 * ((N + 4) * (u * B)) + 13 * (u * Y) - (3 * N + 4) * η ≤ S)
    (he₂ : 1023 / 1024 * (2 * (N + 8) * u * S + 4 * (N + 4) * η) - η ≤ e₂)
    (hR : |R - (S + e₂)| ≤ u * |S + e₂| + η) : -- --- CONCL ---
    B + u * Y + η ≤ R := by -- --- PROOF ---
  have u0 : u ≤ 1 / 9216 := by linarith only [mul_le_mul_of_nonneg_right hN hu, hk]
  have uB := mul_nonneg hu hB
  have uY := mul_nonneg hu hY
  have Nη := mul_le_mul_of_nonneg_right hN hη
  -- the sum may be replaced by its lower bound
  obtain ⟨L, hL⟩ : ∃ L, L = B - 5 / 4 * ((N + 4) * (u * B)) + 13 * (u * Y)
      - (3 * N + 4) * η := ⟨_, rfl⟩
  rw [← hL] at hS
  have BL : 5 / 4 * ((N + 4) * (u * B)) ≤ B := by
    have := mul_le_mul_of_nonneg_right
      (by linarith only [hk, hu, hN] : 5 / 4 * ((N + 4) * u) ≤ 1) hB
    linarith only [this]
  have L0 : -((3 * N + 4) * η) ≤ L := by
    linarith only [hL, BL, hB, uY]
  have R1 := aux_raise hu hη u0 hN hk hS L0 he₂ hR
  -- the raise of the sum pays for the absolute errors
  have z1 := mul_le_mul_of_nonneg_right
    (by linarith only [hk, hu, hN] : (3 / 2 * N + 8) * u ≤ 3 / 256)
    (mul_nonneg (by linarith only [hN] : 0 ≤ 3 * N + 4) hη)
  have z3 := mul_le_mul_of_nonneg_right hk (mul_nonneg (by linarith only [hN] : 0 ≤ 3 * N + 4) hη)
  have z2 := mul_le_mul_of_nonneg_right u0
    (show 0 ≤ 1023 / 1024 * (4 * (N + 4) * η) - η by linarith only [Nη, hη])
  linarith only [R1, aux_gain hu hη hN hk L0, aux_cover hu hN hk hB hY hL, z1, z2, z3, Nη, hη]


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardEmptySide {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {n : ℕ}
    (hk : ((n : ℝ) + 8) * u ≤ 1 / 1024) {A : Fin n → ℝ} {c l up w sg β b : ℝ} (hw : 0 ≤ w)
    (hsg : sg = 1 ∧ β = l - c ∨ sg = -1 ∧ β = c - up) (hb : |b - β| ≤ u * |β| + η)
    {sa : SumTree (Fin n)} {sm : SumTree (Fin 3)} (hsa : sa.leaves.Perm Finset.univ.toList)
    (hsm : sm.leaves.Perm Finset.univ.toList) {a M e₁ g S e₂ R : ℝ}
    (ha : sa.IsComputed u η (fun i => |A i|) a)
    (hM : sm.IsComputed u η ![|c|, |l|, |up|] M)
    (he₁ : 1023 / 1024 * (2 * ((n : ℝ) + 7) * u * M + 4 * 3 * η) - η ≤ e₁)
    (hg : |g - (a + w)| ≤ u * |a + w| + η) (hS : |S - (g + e₁)| ≤ u * |g + e₁| + η)
    (he₂ : 1023 / 1024 * (2 * ((n : ℝ) + 8) * u * S + 4 * ((n : ℝ) + 4) * η) - η ≤ e₂)
    (hR : |R - (S + e₂)| ≤ u * |S + e₂| + η) (h : R < sg * c ∨ R < b) : -- --- CONCL ---
    ¬ ∃ (e : Fin n → ℝ) (δ : ℝ), (∀ i, |e i| ≤ 1) ∧ |δ| ≤ w ∧
      sg * c + sg * ((∑ i, A i * e i) + δ) ≤ 0 ∧
      β - sg * ((∑ i, A i * e i) + δ) ≤ 0 := by -- --- PROOF ---
  rintro ⟨e, δ, he, hδ, h0, h1⟩
  -- a side has at least one factor, else there is no order of its 1-norm
  have n1 : (1 : ℝ) ≤ n := by
    have := sa.one_le_length_leaves
    rw [hsa.length_eq, Finset.length_toList, Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have nu := mul_le_mul_of_nonneg_right n1 hu
  -- the computed 1-norm and sizes
  have ca := SumTree.abs_computed_sub_le_univ hu hη hsa ha (by
    simp only [Fintype.card_fin]; linarith)
  simp only [Fintype.card_fin, abs_abs] at ca
  have cM := SumTree.abs_computed_sub_le_univ hu hη hsm hM (by
    simp only [Fintype.card_fin]; push_cast; linarith)
  simp only [Fin.sum_univ_three, Fintype.card_fin, Matrix.cons_val, abs_abs] at cM
  push_cast at cM
  have Y0 : 0 ≤ |c| + |l| + |up| := by positivity
  have cM' : 1022 / 1024 * (|c| + |l| + |up|) - 6 * η ≤ M := by
    have k := mul_le_mul_of_nonneg_right (by linarith : 3 * u ≤ 1 / 1024) Y0
    linarith [(abs_le.1 cM).1]
  have P0 : 0 ≤ ∑ i, |A i| := Finset.sum_nonneg fun i _ => abs_nonneg (A i)
  have u0 : u ≤ 1 / 9216 := by linarith only [mul_le_mul_of_nonneg_right n1 hu, hk]
  have first := aux_first hu hη u0 n1 (by linarith only [hk, hu]) hw P0 ca hg
  have low := aux_second hu hη u0 n1 hk (add_nonneg P0 hw) Y0 cM' he₁ first.1 first.2 hS
  have key := aux_reach hu hη n1 hk (add_nonneg P0 hw) Y0 low he₂ hR
  -- the form is within the reach
  have hx := abs_le.1 (aux_row (A := A) (e := e) he hδ)
  have uY := mul_nonneg hu Y0
  have hβ : |β| ≤ |c| + |l| + |up| := by
    have := abs_nonneg l
    have := abs_nonneg up
    have := abs_nonneg c
    rcases hsg with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · linarith [abs_sub l c]
    · linarith [abs_sub c up]
  have hb' := (abs_le.1 (hb.trans (add_le_add_left (mul_le_mul_of_nonneg_left hβ hu) _))).2
  have hs : |sg| = 1 := by rcases hsg with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hx' : |sg * ((∑ i, A i * e i) + δ)| ≤ (∑ i, |A i|) + w := by
    rw [abs_mul, hs, one_mul]; exact abs_le.2 hx
  rcases h with h | h
  · linarith [(abs_le.1 hx').1]
  · linarith [(abs_le.1 hx').2]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
