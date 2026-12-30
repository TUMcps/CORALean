module

public import CORALean.Global.Float.SumTreeErrorUniv

@[expose] public section

/-!
# The computed bound of the root of the search on affine forms is a lower bound

A row is at least `c₀ - w₀ + d e` for factors `e` in `[-1, 1]^n`, hence at least `c₀ - w₀ - |d|₁`.
This number is computed to nearest, the 1-norm and two additions, and lowered by `aux_root`'s bound
of their rounding.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `n` – number of factors
* `c₀` – center of the row
* `w₀` – distance of the row from its form
* `Y` – value of the row
* `d` – coefficients of the row
* `e` – factors
* `sa` – order of the 1-norm
* `a` – computed 1-norm
* `k` – computed `|c₀| + w₀`
* `M` – computed sum of the sizes
* `e₁` – computed error
* `g` – computed `c₀ - w₀`
* `h` – computed `g - a`
* `v` – computed bound

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hn` – there is a factor
* `hk` – there are few enough factors for the formula
* `hw` – the distance is not negative
* `he` – the factors are in `[-1, 1]`
* `hY` – the row is at least its form
* `hsa` – `sa` adds every factor once
* `ha` – the 1-norm is computed
* `hkc` – `k` is rounded
* `hM` – `M` is rounded
* `he₁` – `e₁` is `2 (n + 8) u M + 4 (n + 4) η`, up to its own rounding and a flush to zero
* `hg` – `g` is rounded
* `hh` – `h` is rounded
* `hv` – `v` is rounded

## Conclusion
* the computed bound is at most the row
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The error from below, by the sizes of the row. -/
private theorem aux_error {u η N P Q a k M e₁ : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (u0 : u ≤ 1 / 9216)
    (hN : 1 ≤ N) (hk : (N + 8) * u ≤ 1 / 1024) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (ha : |a - P| ≤ 1024 / 1023 * (N * u) * P + 1024 / 1023 * (2 * N - 1) * η)
    (hkc : (1 - u) * Q - η ≤ k) (hM : |M - (a + k)| ≤ u * |a + k| + η)
    (he₁ : 1023 / 1024 * (2 * (N + 8) * u * M + 4 * (N + 4) * η) - η ≤ e₁) : -- --- CONCL ---
    7 / 5 * ((N + 8) * (u * (P + Q))) + 7 / 2 * (N * η) + 13 * η ≤ e₁ := by -- --- PROOF ---
  have Nu : N * u ≤ 1 / 1024 := by linarith only [hk, hu]
  have NuP := mul_le_mul_of_nonneg_right Nu hP
  have Nη := mul_le_mul_of_nonneg_right hN hη
  have uQ := mul_le_mul_of_nonneg_right u0 hQ
  have uη := mul_le_mul_of_nonneg_right u0 hη
  -- the computed sizes are hardly below the exact ones
  have a0 := abs_le.1 ha
  have alo : 99 / 100 * P - 201 / 100 * (N * η) ≤ a := by
    linarith only [a0.1, NuP, Nη, hη, hP]
  have klo : 99 / 100 * Q - η ≤ k := by linarith only [hkc, uQ, hQ]
  have s : 99 / 100 * (P + Q) - 201 / 100 * (N * η) - η ≤ a + k := by linarith only [alo, klo]
  have h1 := mul_le_mul_of_nonneg_right u0 (abs_nonneg (a + k))
  have m : 3 / 4 * (P + Q) - 3 * (N * η) - 3 * η ≤ M := by
    have g := (abs_le.1 hM).1
    rcases abs_cases (a + k) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at g h1 <;>
      linarith only [g, h1, s, Nη, hη, hP, hQ]
  -- the raise at these sizes
  have m1 := mul_le_mul_of_nonneg_left m (mul_nonneg (by linarith only [hN] : 0 ≤ N + 8) hu)
  have z := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ 3 * (N * η) + 3 * η by linarith only [Nη, hη])
  have p := mul_nonneg (mul_nonneg (by linarith only [hN] : 0 ≤ N + 8) hu) (add_nonneg hP hQ)
  linarith only [he₁, m1, z, p, Nη, hη]

/-- The error pays for the roundings of the 1-norm and of the three additions. -/
private theorem aux_numbers {u η N P C w a g h v e₁ c₀ : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (u0 : u ≤ 1 / 9216) (hN : 1 ≤ N) (Nu : N * u ≤ 1 / 1024) (hw : 0 ≤ w) (hP : 0 ≤ P)
    (hC : C = |c₀|)
    (ha : |a - P| ≤ 1024 / 1023 * (N * u) * P + 1024 / 1023 * (2 * N - 1) * η)
    (he₁ : 7 / 5 * ((N + 8) * (u * (P + (C + w)))) + 7 / 2 * (N * η) + 13 * η ≤ e₁)
    (hg : |g - (c₀ - w)| ≤ u * |c₀ - w| + η) (hh : |h - (-a + g)| ≤ u * |-a + g| + η)
    (hv : |v - (h - e₁)| ≤ u * |h - e₁| + η) : -- --- CONCL ---
    v ≤ c₀ - w - P := by -- --- PROOF ---
  have C0 : 0 ≤ C := hC ▸ abs_nonneg _
  have Q0 := add_nonneg C0 hw
  have Nη := mul_le_mul_of_nonneg_right hN hη
  have uP := mul_nonneg hu hP
  have uQ := mul_nonneg hu Q0
  have uη := mul_le_mul_of_nonneg_right u0 hη
  have uNη : u * (N * η) ≤ 1 / 9216 * (N * η) :=
    mul_le_mul_of_nonneg_right u0 (by linarith only [Nη, hη])
  have NuP := mul_le_mul_of_nonneg_right Nu hP
  -- the sizes of the computed parts
  have a0 := abs_le.1 ha
  have aa : |a| ≤ 101 / 100 * P + 201 / 100 * (N * η) :=
    abs_le.2 ⟨by linarith only [a0.1, NuP, Nη, hη, hP], by linarith only [a0.2, NuP, Nη, hη, hP]⟩
  have gq : |c₀ - w| ≤ C + w := by
    rw [hC]; exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hw])
  have g1 := mul_le_mul_of_nonneg_left gq hu
  have gg : |g| ≤ 101 / 100 * (C + w) + η := by
    have t := abs_sub_abs_le_abs_sub g (c₀ - w)
    have uq := mul_le_mul_of_nonneg_right u0 Q0
    linarith only [t, hg, g1, gq, uq, Q0]
  have s1 : |-a + g| ≤ 101 / 100 * (P + (C + w)) + 201 / 100 * (N * η) + η := by
    have t := abs_add_le (-a) g
    rw [abs_neg] at t
    linarith only [t, aa, gg]
  have s2 := mul_le_mul_of_nonneg_left s1 hu
  have hh' : |h| ≤ 102 / 100 * (P + (C + w)) + 3 * (N * η) + 3 * η := by
    have t := abs_sub_abs_le_abs_sub h (-a + g)
    have uq := mul_le_mul_of_nonneg_right u0 (add_nonneg hP Q0)
    linarith only [t, hh, s2, s1, uq, uη, uNη, Nη, hη, hP, Q0]
  -- the last subtraction
  have e0 : 0 ≤ e₁ := by
    have := mul_nonneg (mul_nonneg (by linarith only [hN] : 0 ≤ N + 8) hu) (add_nonneg hP Q0)
    linarith only [he₁, this, Nη, hη]
  have s3 := mul_le_mul_of_nonneg_left
    ((abs_sub h e₁).trans (add_le_add_right (abs_of_nonneg e0).le _)) hu
  have s4 := mul_le_mul_of_nonneg_left hh' hu
  have ue := mul_le_mul_of_nonneg_right u0 e0
  have ea : a ≥ P - 1024 / 1023 * (N * (u * P)) - 201 / 100 * (N * η) := by
    linarith only [a0.1, Nη, hη]
  have nP : 0 ≤ N * (u * P) := mul_nonneg (by linarith only [hN]) uP
  have nQ : 0 ≤ N * (u * (C + w)) := mul_nonneg (by linarith only [hN]) uQ
  linarith only [(abs_le.1 hv).2, (abs_le.1 hh).2, (abs_le.1 hg).2, s2, s3, s4, g1, ue, he₁, ea,
    nP, nQ, uP, uQ, uη, uNη, Nη, hη]


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardAffineRoot_le {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {n : ℕ} (hn : 0 < n)
    (hk : ((n : ℝ) + 8) * u ≤ 1 / 1024) {c₀ w₀ Y : ℝ} {d e : Fin n → ℝ} (hw : 0 ≤ w₀)
    (he : ∀ i, |e i| ≤ 1) (hY : c₀ - w₀ + ∑ i, d i * e i ≤ Y) {sa : SumTree (Fin n)}
    (hsa : sa.leaves.Perm Finset.univ.toList) {a k M e₁ g h v : ℝ}
    (ha : sa.IsComputed u η (fun i => |d i|) a)
    (hkc : |k - (|c₀| + w₀)| ≤ u * |(|c₀| + w₀)| + η) (hM : |M - (a + k)| ≤ u * |a + k| + η)
    (he₁ : 1023 / 1024 * (2 * ((n : ℝ) + 8) * u * M + 4 * ((n : ℝ) + 4) * η) - η ≤ e₁)
    (hg : |g - (c₀ - w₀)| ≤ u * |c₀ - w₀| + η) (hh : |h - (-a + g)| ≤ u * |-a + g| + η)
    (hv : |v - (h - e₁)| ≤ u * |h - e₁| + η) : -- --- CONCL ---
    v ≤ Y := by -- --- PROOF ---
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- the computed 1-norm
  have ca := SumTree.abs_computed_sub_le_univ hu hη hsa ha (by
    simp only [Fintype.card_fin]; linarith only [hk, hu])
  simp only [Fintype.card_fin, abs_abs] at ca
  -- the form is at least minus its 1-norm
  have form : -(∑ i, |d i|) ≤ ∑ i, d i * e i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := (abs_mul (d i) (e i)).le.trans (mul_le_of_le_one_right (abs_nonneg _) (he i))
    linarith only [(abs_le.1 h).1]
  have u0 : u ≤ 1 / 9216 := by linarith only [mul_le_mul_of_nonneg_right n1 hu, hk]
  have P0 : 0 ≤ ∑ i, |d i| := Finset.sum_nonneg fun i _ => abs_nonneg (d i)
  -- the sum of the center and the distance from below
  have klo : (1 - u) * (|c₀| + w₀) - η ≤ k := by
    have q := add_nonneg (abs_nonneg c₀) hw
    rw [abs_of_nonneg q] at hkc
    linarith only [(abs_le.1 hkc).1]
  have err := aux_error hu hη u0 n1 hk P0 (add_nonneg (abs_nonneg c₀) hw) ca klo hM he₁
  have key := aux_numbers hu hη u0 n1 (by linarith only [hk, hu]) hw P0 rfl ca err hg hh hv
  linarith only [key, form, hY]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
