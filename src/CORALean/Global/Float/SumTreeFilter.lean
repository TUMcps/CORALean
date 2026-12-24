module

public import CORALean.Global.Float.SumTreeErrorComputed

@[expose] public section

/-!
# A floating-point filter for the sign of a sum

For a row `a`, an offset `b` and a point `x` the terms are the products `a i * x i` and `-b`. The
threshold `e` is `k m + d` in two rounded operations, for `m` the computed magnitudes, `k` at least
`2 n u` and `d` at least `8 n η`. A computed sum above `e` proves `b < a x`, one below `-e` proves
`a x < b`; in between the filter does not decide. The doubles have `u = 2 ^ (-53)` and `η = 2 ^
(-1075)`, the floats of 32 bits `2 ^ (-24)` and `2 ^ (-150)` (`abs_nearestAt_sub_le`), as long as
nothing overflows.

## Inputs
* `ι` – names of the terms
* `u` – relative error of an operation
* `η` – absolute error of an operation
* `x` – exact terms
* `t` – order of the sum
* `s` – order of the magnitudes
* `v` – computed sum
* `m` – computed magnitudes
* `k` – factor of the magnitudes
* `d` – constant part of the threshold
* `p` – computed product
* `e` – computed threshold

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hp` – both orders have the same terms
* `h` – the sum is computed in its order
* `hm` – the magnitudes are computed in theirs
* `hm0` – the computed magnitudes are not negative
* `hn` – at most `1 / (64 u)` terms
* `hk` – the factor is large enough
* `hd` – the constant part is large enough
* `hkm` – the product is rounded
* `he` – the threshold is rounded

## Conclusion
* sign of the exact sum
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

private theorem aux_threshold {u η b q c d p e : ℝ} (hu : 64 * u ≤ 1) (hη : 0 ≤ η) (hq : η ≤ q)
    (hb : 0 ≤ b) (hc : 2 * b ≤ c) (hd : 8 * q ≤ d) (hp : |p - c| ≤ u * |c| + η)
    (he : |e - (p + d)| ≤ u * |p + d| + η) : -- --- CONCL ---
    32 / 31 * (b + 2 * q) ≤ e := by -- --- PROOF ---
  rw [abs_of_nonneg (show 0 ≤ c by linarith)] at hp
  have h1 : u * c ≤ 1 / 64 * c := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have p1 := (abs_le.1 hp).1
  -- the threshold before the last rounding
  have h2 : 0 ≤ p + d := by linarith
  rw [abs_of_nonneg h2] at he
  have h3 : u * (p + d) ≤ 1 / 64 * (p + d) := mul_le_mul_of_nonneg_right (by linarith) h2
  have p2 := (abs_le.1 he).1
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem SumTree.sign_of_filter {ι : Type} {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    {x : ι → ℝ} {t s : SumTree ι} (hp : s.leaves.Perm t.leaves) {v m k d p e : ℝ}
    (h : t.IsComputed u η x v) (hm : s.IsComputed u η (fun i => |x i|) m) (hm0 : 0 ≤ m)
    (hn : 64 * t.leaves.length * u ≤ 1) (hk : 2 * t.leaves.length * u ≤ k)
    (hd : 8 * t.leaves.length * η ≤ d)
    (hkm : |p - k * m| ≤ u * |k * m| + η) (he : |e - (p + d)| ≤ u * |p + d| + η) : -- --- CONCL ---
    (e < v → 0 < (t.leaves.map x).sum) ∧ (v < -e → (t.leaves.map x).sum < 0) := by -- --- PROOF ---
  have hb := SumTree.abs_computed_sub_le_of_magnitude hu hη hp h hm (by nlinarith)
  have hn1 : (1 : ℝ) ≤ t.leaves.length := by exact_mod_cast t.one_le_length_leaves
  set n := t.leaves.length
  have hnu : 0 ≤ (n : ℝ) * u := by positivity
  have hu1 : 64 * u ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hn1 hu
    linarith
  have hnm : 0 ≤ n * u * m := mul_nonneg hnu hm0
  have hkm' : 2 * (n * u * m) ≤ k * m := by
    have := mul_le_mul_of_nonneg_right hk hm0
    linarith
  -- the computed threshold is above the bound
  have hE := aux_threshold hu1 hη (le_mul_of_one_le_left hη hn1) hnm hkm' (by linarith) hkm he
  have hE' : n * (u * m + 2 * η) / (1 - 2 * n * u) ≤ e := by
    refine le_trans ?_ hE
    rw [div_le_iff₀ (by linarith), show n * (u * m + 2 * η) = n * u * m + 2 * (n * η) by ring]
    have h0 : 0 ≤ n * u * m + 2 * (n * η) := by positivity
    have h1 := mul_le_mul_of_nonneg_left (show 31 / 32 ≤ 1 - 2 * n * u by linarith) h0
    linarith
  have := abs_le.1 (hb.trans hE')
  exact ⟨fun h => by linarith, fun h => by linarith⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
