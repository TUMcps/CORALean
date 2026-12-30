module

public import CORALean.Global.Float.SumTreeErrorUniv

@[expose] public section

/-!
# The computed form of a row is within its computed distance of the row

The backward pass gives a value `low` of a row's exact form `A₀ e + low + |A₀|₁`, lowered by a bound
`lost` of its own rounding. The search on affine forms keeps the computed coefficients `A`, the
center `c = low + |A|₁` and the distance `w = up (2 lost + e₁)`, `e₁` a bound of the rounding of the
center. The row is within `w` of `A e + c`, and at most `e₁` below it, where the pass's loss counts
already.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `n` – number of factors
* `A` – computed coefficients of the row
* `A₀` – exact coefficients of the row
* `e` – factors
* `low` – value of the backward pass
* `lost` – what the pass has lowered it by
* `z` – exact value of the row
* `sa` – order of the 1-norm
* `a` – computed 1-norm
* `c` – computed center
* `M` – computed sum of the sizes
* `e₁` – computed distance below
* `g` – computed sum of twice the lost and this distance
* `e₂` – computed error of that addition
* `w` – computed distance

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hn` – there is a factor
* `hk` – there are few enough factors for the formula
* `hl` – the lost is not negative
* `he` – the factors are in `[-1, 1]`
* `hA` – a coefficient is rounded
* `hlow` – the pass is a lower bound: the row is at least the exact form above `low`
* `hupp` – and at most twice the lost above it
* `hsa` – `sa` adds every factor once
* `ha` – the 1-norm is computed
* `hc` – the center is rounded
* `hM` – `M` is rounded
* `he₁` – `e₁` is `2 (n + 10) u M + 8 n η`, up to its own rounding and a flush to zero
* `hg` – `g` is rounded
* `he₂` – `e₂` is `16 u g + 16 η`, up to its own rounding and a flush to zero
* `hw` – `w` is rounded

## Conclusion
* the row is within the computed distance of `A e + c`, and at most `e₁` below it
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The computed coefficients and their 1-norm against the exact ones. -/
private theorem aux_coefficients {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (u0 : u ≤ 1 / 9216) {n : ℕ}
    {A A₀ e : Fin n → ℝ} (he : ∀ i, |e i| ≤ 1)
    (hA : ∀ i, |A i - A₀ i| ≤ u * |A₀ i| + η) : -- --- CONCL ---
    |(∑ i, A₀ i * e i) - (∑ i, A i * e i)| ≤ 101 / 100 * (u * ∑ i, |A i|) + 101 / 100 * (n * η) ∧
      |(∑ i, |A₀ i|) - (∑ i, |A i|)|
        ≤ 101 / 100 * (u * ∑ i, |A i|) + 101 / 100 * (n * η) := by -- --- PROOF ---
  -- the errors of the coefficients, together
  have D : ∑ i, |A₀ i - A i| ≤ u * (∑ i, |A₀ i|) + n * η := by
    refine (Finset.sum_le_sum fun i _ => (abs_sub_comm _ _).trans_le (hA i)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have P : |(∑ i, |A₀ i|) - (∑ i, |A i|)| ≤ ∑ i, |A₀ i - A i| := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => abs_abs_sub_abs_le_abs_sub _ _)
  have F : |(∑ i, A₀ i * e i) - (∑ i, A i * e i)| ≤ ∑ i, |A₀ i - A i| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (he i)
  -- and by the computed ones
  have P0 : 0 ≤ ∑ i, |A i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have P1 : 0 ≤ ∑ i, |A₀ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have nη := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hη
  have k := mul_le_mul_of_nonneg_right u0 P1
  have P2 : ∑ i, |A₀ i| ≤ 1001 / 1000 * (∑ i, |A i|) + 1001 / 1000 * (n * η) := by
    linarith only [(abs_le.1 P).2, D, k, P0, nη]
  have k2 := mul_le_mul_of_nonneg_left P2 hu
  have k3 := mul_le_mul_of_nonneg_right u0 nη
  have D' : ∑ i, |A₀ i - A i|
      ≤ 101 / 100 * (u * ∑ i, |A i|) + 101 / 100 * (n * η) := by
    linarith only [D, k2, k3, nη, mul_nonneg hu P0]
  exact ⟨F.trans D', P.trans D'⟩

/-- The distance below pays for the roundings of the center and of the coefficients. -/
private theorem aux_below {u η N P low a c M e₁ : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (u0 : u ≤ 1 / 9216)
    (hN : 1 ≤ N) (hk : (N + 10) * u ≤ 1 / 1024) (hP : 0 ≤ P)
    (ha : |a - P| ≤ 1024 / 1023 * (N * u) * P + 1024 / 1023 * (2 * N - 1) * η)
    (hc : |c - (low + a)| ≤ u * |low + a| + η)
    (hM : |M - (|low| + a * 2)| ≤ u * |(|low| + a * 2)| + η)
    (he₁ : 1023 / 1024 * (2 * (N + 10) * u * M + 4 * (2 * N) * η) - η ≤ e₁) : -- --- CONCL ---
    |low + P - c| + 2 * (101 / 100 * (u * P) + 101 / 100 * (N * η)) ≤ e₁ := by -- --- PROOF ---
  have Nu : N * u ≤ 1 / 1024 := by linarith only [hk, hu]
  have Nη := mul_le_mul_of_nonneg_right hN hη
  have NuP := mul_le_mul_of_nonneg_right Nu hP
  have uη := mul_le_mul_of_nonneg_right u0 hη
  have L0 := abs_nonneg low
  -- the computed 1-norm from both sides
  have a0 := abs_le.1 ha
  have alo : 99 / 100 * P - 201 / 100 * (N * η) ≤ a := by
    linarith only [a0.1, NuP, Nη, hη, hP]
  have aa : |a| ≤ a + 5 * (N * η) := by
    refine abs_le.2 ⟨?_, by linarith only [Nη, hη]⟩
    linarith only [alo, hP, Nη, hη]
  -- the computed sizes
  have s0 : 0 ≤ |low| + a * 2 + 5 * (N * η) := by linarith only [alo, L0, hP, Nη, hη]
  have h1 : |(|low| + a * 2)| ≤ |low| + a * 2 + 9 * (N * η) :=
    abs_le.2 ⟨by linarith only [alo, L0, hP, Nη, hη], by linarith only [Nη, hη]⟩
  have h2 := mul_le_mul_of_nonneg_left h1 hu
  have h3 := mul_le_mul_of_nonneg_right u0 s0
  have uNη : u * (N * η) ≤ 1 / 9216 * (N * η) :=
    mul_le_mul_of_nonneg_right u0 (by linarith only [Nη, hη])
  have m : 3 / 4 * (|low| + a + P) - 3 * (N * η) - 2 * η ≤ M := by
    linarith only [(abs_le.1 hM).1, h2, h3, uNη, alo, s0, L0, hP, Nη, hη]
  have m1 := mul_le_mul_of_nonneg_left m (mul_nonneg (by linarith only [hN] : 0 ≤ N + 10) hu)
  have z := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ 3 * (N * η) + 2 * η by linarith only [Nη, hη])
  -- the rounding of the center
  have c1 : |low + a| ≤ |low| + a + 5 * (N * η) :=
    (abs_add_le _ _).trans (by linarith only [aa])
  have c2 := mul_le_mul_of_nonneg_left c1 hu
  have c3 : |low + P - c| ≤ u * |low + a| + η + |a - P| := by
    have h := abs_sub_le (low + P) (low + a) c
    rw [abs_sub_comm (low + a), show low + P - (low + a) = P - a by ring, abs_sub_comm P] at h
    linarith only [h, hc]
  have y : 0 ≤ u * (|low| + a + 5 * (N * η)) :=
    mul_nonneg hu (by linarith only [alo, hP, L0, Nη, hη])
  have p : 0 ≤ N * (u * P) := mul_nonneg (by linarith only [hN]) (mul_nonneg hu hP)
  have q : 0 ≤ N * (u * (|low| + a + 5 * (N * η))) := mul_nonneg (by linarith only [hN]) y
  have uP := mul_nonneg hu hP
  have r : N * (u * (N * η)) ≤ 1 / 1024 * (N * η) := by
    have := mul_le_mul_of_nonneg_right Nu (show 0 ≤ N * η by linarith only [Nη, hη])
    linarith only [this]
  linarith only [c3, c2, ha, he₁, m1, z, y, p, q, r, uP, uNη, uη, Nη, hη]

/-- The raise of a sum of two sizes, its two additions rounded, is at least the exact sum. -/
private theorem aux_raise {u η S g e r : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (u0 : u ≤ 1 / 9216)
    (hS : 0 ≤ S) (hg : |g - S| ≤ u * |S| + η)
    (he : 1023 / 1024 * (2 * 8 * u * g + 4 * 4 * η) - η ≤ e)
    (hr : |r - (g + e)| ≤ u * |g + e| + η) : -- --- CONCL ---
    S ≤ r := by -- --- PROOF ---
  have uS := mul_nonneg hu hS
  have uη := mul_le_mul_of_nonneg_right u0 hη
  rw [abs_of_nonneg hS] at hg
  have g0 := abs_le.1 hg
  have uuS := mul_le_mul_of_nonneg_right u0 uS
  have uS' := mul_le_mul_of_nonneg_right u0 hS
  have gl : -(2 * η) ≤ g := by linarith only [g0.1, uS, uS', hS, hη]
  have k := mul_le_mul_of_nonneg_left gl hu
  have T : g + 1023 / 1024 * (2 * 8 * u * g) + 14 * η ≤ g + e := by
    linarith only [he, hη]
  have T0 : 0 ≤ g + e := by linarith only [T, gl, k, uη, hη]
  rw [abs_of_nonneg T0] at hr
  have m := mul_le_mul_of_nonneg_left T (by linarith only [u0] : 0 ≤ 1 - u)
  -- the factor of the raise, and what it gains over the rounding of the sum
  obtain ⟨f, hf⟩ : ∃ f, f = (1 - u) * (1 + 1023 / 1024 * (2 * 8 * u)) := ⟨_, rfl⟩
  have uu := mul_le_mul_of_nonneg_right u0 hu
  have f1 : 1 + 2 * u ≤ f := by rw [hf]; linarith only [uu, hu]
  have f2 : f ≤ 101 / 100 := by rw [hf]; linarith only [u0, hu, mul_nonneg hu hu]
  have a := mul_le_mul_of_nonneg_left (show S - u * S - η ≤ g by linarith only [g0.1])
    (by linarith only [f1, hu] : 0 ≤ f)
  have b := mul_le_mul_of_nonneg_right f1 (show 0 ≤ S - u * S by linarith only [uS', hS, hu])
  have c := mul_le_mul_of_nonneg_right f2 hη
  have d : f * g = (1 - u) * (g + 1023 / 1024 * (2 * 8 * u * g)) := by rw [hf]; ring
  linarith only [(abs_le.1 hr).1, m, a, b, c, d, uS, uuS, uη, hη]


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardAffineForm_holds {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {n : ℕ} (hn : 0 < n)
    (hk : ((n : ℝ) + 10) * u ≤ 1 / 1024) {A A₀ e : Fin n → ℝ} {low lost z : ℝ} (hl : 0 ≤ lost)
    (he : ∀ i, |e i| ≤ 1) (hA : ∀ i, |A i - A₀ i| ≤ u * |A₀ i| + η)
    (hlow : (∑ i, A₀ i * e i) + low + ∑ i, |A₀ i| ≤ z)
    (hupp : z ≤ (∑ i, A₀ i * e i) + low + (∑ i, |A₀ i|) + 2 * lost) {sa : SumTree (Fin n)}
    (hsa : sa.leaves.Perm Finset.univ.toList) {a c M e₁ g e₂ w : ℝ}
    (ha : sa.IsComputed u η (fun i => |A i|) a) (hc : |c - (low + a)| ≤ u * |low + a| + η)
    (hM : |M - (|low| + a * 2)| ≤ u * |(|low| + a * 2)| + η)
    (he₁ : 1023 / 1024 * (2 * ((n : ℝ) + 10) * u * M + 4 * (2 * (n : ℝ)) * η) - η ≤ e₁)
    (hg : |g - (2 * lost + e₁)| ≤ u * |2 * lost + e₁| + η)
    (he₂ : 1023 / 1024 * (2 * 8 * u * g + 4 * 4 * η) - η ≤ e₂)
    (hw : |w - (g + e₂)| ≤ u * |g + e₂| + η) : -- --- CONCL ---
    (∑ i, A i * e i) + c - e₁ ≤ z ∧ z ≤ (∑ i, A i * e i) + c + w := by -- --- PROOF ---
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have u0 : u ≤ 1 / 9216 := by linarith only [mul_le_mul_of_nonneg_right n1 hu, hk]
  have P0 : 0 ≤ ∑ i, |A i| := Finset.sum_nonneg fun i _ => abs_nonneg (A i)
  -- the computed 1-norm
  have ca := SumTree.abs_computed_sub_le_univ hu hη hsa ha (by
    simp only [Fintype.card_fin]; linarith only [hk, hu])
  simp only [Fintype.card_fin, abs_abs] at ca
  obtain ⟨hF, hP⟩ := aux_coefficients hu hη u0 he hA
  have below := aux_below hu hη u0 n1 hk P0 ca hc hM he₁
  -- the distance of the center and the coefficients
  have e0 : 0 ≤ e₁ := le_trans (add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two
    (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hu P0))
      (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hη))))) below
  have key := aux_raise hu hη u0 (add_nonneg (mul_nonneg zero_le_two hl) e0) hg he₂ hw
  have f := abs_le.1 hF
  have p := abs_le.1 hP
  have q := abs_le.1 (le_refl |low + (∑ i, |A i|) - c|)
  exact ⟨by linarith only [hlow, f.1, p.1, q.1, below],
    by linarith only [hupp, f.2, p.2, q.2, below, key]⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
