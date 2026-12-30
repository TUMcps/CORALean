module

public import CORALean.Global.Float.SumTreeErrorLinear
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The computed bound of a factor holds

A constraint `Σ C_k β_k ≤ b` bounds a factor with `C_j > 0` by `(b - Σ_(k ≠ j) m_k) / C_j`, where
`m_k` is the least value of `C_k β_k` on the factors' box. The code sums all `m_k`, takes away that
of `j`, subtracts and divides, all to nearest. With `b` raised beforehand by the outward error of
`|b| + Σ |C|`, the quotient is an upper bound. For `C_j < 0` this is the lower bound, with `-C_j`
and `-β_j` in place of `C_j` and `β_j`.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `q` – number of factors
* `j` – factor
* `C` – coefficients
* `m` – least values of the products on the box
* `b` – offset
* `s` – order of the sum of the least values
* `T` – computed sum of the least values
* `p` – computed least value of factor `j`
* `o` – computed sum without it
* `M` – computed sizes
* `e` – computed error
* `b'` – computed raised offset
* `t` – computed numerator
* `h` – computed bound
* `β` – factors

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hηu` – the absolute error is at most the relative one
* `hq` – few enough factors for the formula
* `hm` – the box lies in `[-1, 1]`, so a least value is at most the size of its coefficient
* `hj` – the coefficient of the factor is positive
* `hs` – the sum takes all factors
* `hT` – the sum is computed
* `hp` – `p` is a rounded product
* `ho` – `o` is `T - p`, rounded
* `hM` – `M` holds the sizes up to its rounding
* `he` – `e` is `2 (k + 4) u M + 4 N η` with `k = q + 8` and `N = 4 q + 8`, up to its own rounding
  and a flush to zero
* `hb'` – `b'` is `b + e`, rounded
* `ht` – `t` is `b' - o`, rounded
* `hh` – `h` is `t / C_j`, rounded
* `hβ` – the products are at least their least values
* `hC` – the factors satisfy the constraint

## Conclusion
* the factor is at most its computed bound
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The sum of the others, `A` the sizes, `X` the exact sum of all and `x` the value taken away. -/
private theorem aux_others {u η q A X x T p o : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hq1 : 1 ≤ q)
    (hq : (q + 12) * u ≤ 1 / 1024) (hA : 0 ≤ A) (hX : |X| ≤ A) (hx : |x| ≤ A)
    (hT : |T - X| ≤ 1024 / 1023 * (q * u) * A + 1024 / 1023 * (2 * q - 1) * η)
    (hp : |p - x| ≤ u * |x| + η) (ho : |o - (T - p)| ≤ u * |T - p| + η) : -- --- CONCL ---
    |o - (X - x)|
      ≤ 1.001 * (q * u * A) + 3.1 * (u * A) + 2.1 * (q * η) + 2 * η := by -- --- PROOF ---
  have q0 : 0 ≤ q * u := by positivity
  have hu1 : u ≤ 1 / 12288 := by linarith
  have qη : η ≤ q * η := le_mul_of_one_le_left hη hq1
  have a1 := mul_le_mul_of_nonneg_left hx hu
  have a2 : q * u * A ≤ 1 / 1024 * A := mul_le_mul_of_nonneg_right (by linarith) hA
  have a3 : u * A ≤ 1 / 12288 * A := mul_le_mul_of_nonneg_right hu1 hA
  have a4 : 0 ≤ u * A := by positivity
  have a5 : u * η ≤ 1 / 12288 * η := mul_le_mul_of_nonneg_right hu1 hη
  have a6 : q * u * η ≤ 1 / 1024 * η := mul_le_mul_of_nonneg_right (by linarith) hη
  -- step by step
  have b1 := abs_le.1 hT
  have b2 := abs_le.1 hp
  have b3 := abs_le.1 hX
  have b4 := abs_le.1 hx
  have b5 : |T - p| ≤ 2.01 * A + 1.001 * (2 * q - 1) * η + 1.01 * η :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have b6 := mul_le_mul_of_nonneg_left b5 hu
  have b7 := abs_le.1 ho
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The computed error from the exact sizes `B + A`. -/
private theorem aux_error {u η q S M e : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hq1 : 1 ≤ q)
    (hq : (q + 12) * u ≤ 1 / 1024) (hS : 0 ≤ S) (hM : 1023 / 1024 * S - 4 * (q + 1) * η ≤ M)
    (he : 1023 / 1024 * (2 * (q + 12) * u * M + 4 * (4 * q + 8) * η) - η ≤ e) : -- --- CONCL ---
    1.99 * ((q + 12) * u * S) + 15.9 * (q * η) + 30 * η ≤ e := by -- --- PROOF ---
  have h1 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ (q + 12) * u)
  have h2 := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ 4 * (q + 1) * η)
  have h3 : 0 ≤ (q + 12) * u * S := by positivity
  have h4 : 0 ≤ q * η := by positivity
  linarith

/-- A rounded quotient times its denominator. -/
private theorem aux_times {u η A t c h : ℝ} (hη : 0 ≤ η) (hηu : η ≤ u) (hc : 0 < c) (hcA : c ≤ A)
    (hh : |h - t / c| ≤ u * |t / c| + η) : -- --- CONCL ---
    |c * h - t| ≤ u * |t| + u * A := by -- --- PROOF ---
  have e : c * (t / c) = t := mul_div_cancel₀ t hc.ne'
  have h1 : c * h - t = c * (h - t / c) := by rw [mul_sub, e]
  have h2 := mul_le_mul_of_nonneg_left hh hc.le
  have h3 : c * (u * |t / c| + η) = u * |t| + c * η := by
    rw [show |t| = c * |t / c| by rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc, e]]
    ring
  have h4 := mul_le_mul hcA hηu hη (hc.le.trans hcA)
  rw [h1, abs_mul, abs_of_pos hc]
  linarith

/-- The computed numerator from the raised offset, `ε` the error of the sum of the others. -/
private theorem aux_numerator {u η ε A B b X o e b' t : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 12288)
    (hη : 0 ≤ η) (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 ≤ ε) (e0 : 0 ≤ e) (hX : |X| ≤ 2 * A)
    (hb : |b| ≤ B) (ho : |o - X| ≤ ε) (hb' : |b' - (b + e)| ≤ u * |b + e| + η)
    (ht : |t - (b' - o)| ≤ u * |b' - o| + η) : -- --- CONCL ---
    |t| ≤ 1.02 * B + 1.02 * e + 2.02 * A + 1.02 * ε + 3 * η
      ∧ b - X + e - ε - (2.01 * (u * B) + 2.01 * (u * e) + 2.01 * (u * A)
        + 1.01 * (u * ε) + 3 * η) ≤ t := by -- --- PROOF ---
  have n1 : u * η ≤ 1 / 12288 * η := mul_le_mul_of_nonneg_right hu1 hη
  have n2 : u * e ≤ 1 / 12288 * e := mul_le_mul_of_nonneg_right hu1 e0
  have n3 : u * B ≤ 1 / 12288 * B := mul_le_mul_of_nonneg_right hu1 hB
  -- the raised offset
  have a1 := mul_le_mul_of_nonneg_left
    ((abs_add_le b e).trans (add_le_add hb (abs_of_nonneg e0).le)) hu
  have a2 := abs_le.1 hb'
  have a3 := abs_le.1 hb
  have a4 := abs_le.1 ho
  have a5 := abs_le.1 hX
  -- the difference
  have b1 : |b' - o| ≤ 1.001 * B + 1.001 * e + 2 * A + ε + 1.001 * η :=
    abs_le.2 ⟨by linarith only [a1, a2.1, a3.1, a4.2, a5.2, n1, n2, n3, e0, hB, hA, hε, hη],
      by linarith only [a1, a2.2, a3.2, a4.1, a5.1, n1, n2, n3, e0, hB, hA, hε, hη]⟩
  have b2 := mul_le_mul_of_nonneg_left b1 hu
  have b3 := (abs_le.1 ht).1
  have b4 := mul_le_mul_of_nonneg_right hu1 (abs_nonneg (b' - o))
  have b5 := abs_sub_abs_le_abs_sub t (b' - o)
  refine ⟨by linarith only [b1, b4, b5, ht, hA, hB, hε, e0, hη], ?_⟩
  have m1 : 0 ≤ u * B := by positivity
  have m2 : 0 ≤ u * e := by positivity
  have m3 : 0 ≤ u * A := by positivity
  have m4 : 0 ≤ u * ε := by positivity
  linarith only [a1, a2.1, a4.2, b2, b3, n1, m1, m2, m3, m4, hη]

/-- The quotient times the coefficient, `B` the size of the offset and `Y` the exact numerator. -/
private theorem aux_quotient {u η q A B b X o M e b' t c h : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hηu : η ≤ u) (hq1 : 1 ≤ q) (hq : (q + 12) * u ≤ 1 / 1024) (hA : 0 ≤ A) (hX : |X| ≤ 2 * A)
    (hb : |b| ≤ B)
    (ho : |o - X| ≤ 1.001 * (q * u * A) + 3.1 * (u * A) + 2.1 * (q * η) + 2 * η)
    (hM : 1023 / 1024 * (B + A) - 4 * (q + 1) * η ≤ M)
    (he : 1023 / 1024 * (2 * (q + 12) * u * M + 4 * (4 * q + 8) * η) - η ≤ e)
    (hb' : |b' - (b + e)| ≤ u * |b + e| + η) (ht : |t - (b' - o)| ≤ u * |b' - o| + η)
    (hc : 0 < c) (hcA : c ≤ A) (hh : |h - t / c| ≤ u * |t / c| + η) : -- --- CONCL ---
    b - X ≤ c * h := by -- --- PROOF ---
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  have q0 : 0 ≤ q * u := by positivity
  have qη : 0 ≤ q * η := by positivity
  have hu1 : u ≤ 1 / 12288 := by linarith
  have he1 := aux_error hu hη hq1 hq (add_nonneg hB hA) hM he
  -- nothing here is negative
  have n1 : 0 ≤ q * u * A := by positivity
  have n2 : 0 ≤ q * u * B := by positivity
  have n3 : 0 ≤ u * A := by positivity
  have n4 : 0 ≤ u * B := by positivity
  have e0 : 0 ≤ e := by linarith
  have n5 : u * e ≤ 1 / 12288 * e := mul_le_mul_of_nonneg_right hu1 e0
  have n6 : u * η ≤ 1 / 12288 * η := mul_le_mul_of_nonneg_right hu1 hη
  have n7 : u * (q * η) ≤ 1 / 12288 * (q * η) := mul_le_mul_of_nonneg_right hu1 qη
  have n8 : q * u * A ≤ 1 / 1024 * A := mul_le_mul_of_nonneg_right (by linarith) hA
  have n9 : u * A ≤ 1 / 12288 * A := mul_le_mul_of_nonneg_right hu1 hA
  have n10 : u * B ≤ 1 / 12288 * B := mul_le_mul_of_nonneg_right hu1 hB
  -- the numerator, then the quotient
  set ε := 1.001 * (q * u * A) + 3.1 * (u * A) + 2.1 * (q * η) + 2 * η with hε
  have ε0 : 0 ≤ ε := by positivity
  have n11 : u * ε ≤ 1 / 12288 * ε := mul_le_mul_of_nonneg_right hu1 ε0
  obtain ⟨b1, b2⟩ := aux_numerator hu hu1 hη hA hB ε0 e0 hX hb ho hb' ht
  have b3 := mul_le_mul_of_nonneg_left b1 hu
  have c1 := (abs_le.1 (aux_times hη hηu hc hcA hh)).1
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardFactorBound_holds {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hηu : η ≤ u) {q : ℕ}
    (hq : ((q : ℝ) + 12) * u ≤ 1 / 1024) {j : Fin q} {C m : Fin q → ℝ} {b : ℝ}
    (hm : ∀ k, |m k| ≤ |C k|) (hj : 0 < C j) {s : SumTree (Fin q)}
    (hs : s.leaves.Perm Finset.univ.toList) {T p o M e b' t h : ℝ} (hT : s.IsComputed u η m T)
    (hp : |p - m j| ≤ u * |m j| + η) (ho : |o - (T - p)| ≤ u * |T - p| + η)
    (hM : 1023 / 1024 * (|b| + ∑ k, |C k|) - 4 * (q + 1) * η ≤ M)
    (he : 1023 / 1024 * (2 * ((q : ℝ) + 12) * u * M + 4 * (4 * q + 8) * η) - η ≤ e)
    (hb' : |b' - (b + e)| ≤ u * |b + e| + η) (ht : |t - (b' - o)| ≤ u * |b' - o| + η)
    (hh : |h - t / C j| ≤ u * |t / C j| + η) {β : Fin q → ℝ} (hβ : ∀ k, m k ≤ C k * β k)
    (hC : ∑ k, C k * β k ≤ b) : -- --- CONCL ---
    β j ≤ h := by -- --- PROOF ---
  have hq1 : (1 : ℝ) ≤ q := by
    have := j.pos
    exact_mod_cast this
  have h1 : ∑ k, |m k| ≤ ∑ k, |C k| := Finset.sum_le_sum fun k _ => hm k
  have hX : |∑ k, m k| ≤ ∑ k, |C k| := (Finset.abs_sum_le_sum_abs _ _).trans h1
  have hcA : |C j| ≤ ∑ k, |C k| :=
    Finset.single_le_sum (f := fun k => |C k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  have hx := (hm j).trans hcA
  have hA : 0 ≤ ∑ k, |C k| := (abs_nonneg _).trans hcA
  -- the computed sum of all least values
  have hT' := SumTree.abs_computed_sub_le_linear (k := q) hu hη (by linarith) hT
    (by simp [hs.length_eq])
  rw [(hs.map _).sum_eq, (hs.map _).sum_eq, Finset.sum_map_toList, Finset.sum_map_toList] at hT'
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1024 / 1023 * ((q : ℝ) * u))
  have h3 := aux_others hu hη hq1 hq hA hX hx (hT'.trans (by linarith)) hp ho
  have h4 := aux_quotient hu hη hηu hq1 hq hA (by
    have := abs_sub (∑ k, m k) (m j)
    linarith) le_rfl h3 hM he hb' ht hj ((le_abs_self _).trans hcA) hh
  -- the exact bound: the other products are at least their least values
  have h5 : ∑ k, m k - m j ≤ ∑ k, C k * β k - C j * β j := by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ j),
      ← Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    exact Finset.sum_le_sum fun k _ => hβ k
  exact le_of_mul_le_mul_left (by linarith : C j * β j ≤ C j * h) hj

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
