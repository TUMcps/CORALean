module

public import CORALean.Global.Float.SumTreeLeRaised

@[expose] public section

/-!
# A computed sum raised by its error and other shares holds both

A backward pass ends with one sum, the row at the input interval and all constants. It is raised
once by the outward error `e` of this sum and by the shares `σ` that the steps before have lost,
rounded up. The raised number is at least the exact sum plus the shares.

## Inputs
* `ι` – names of the terms
* `κ` – names of the magnitudes
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `k` – number of terms
* `N` – number of operations
* `x` – exact terms
* `s` – order of their sum
* `v` – computed sum
* `y` – magnitudes
* `r` – order of the sum of the magnitudes
* `M` – computed sum of the magnitudes
* `e` – computed error
* `σ` – shares of other steps
* `L` – computed error with the shares
* `v'` – computed raised sum

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hk` – the sum has few enough terms for the formula
* `hv` – `v` is computed in the order `s`
* `hs` – `s` has at most `k` terms
* `hN` – and at most `N`
* `hM` – `M` is computed in the order `r`
* `hy` – the magnitudes are not negative
* `hr` – `r` has at most `k + 4` terms
* `hR` – and at most `4 N`
* `hxy` – the magnitudes bound the terms in sum
* `he` – `e` is `2 (k + 4) u M + 4 N η` up to its own rounding and a flush to zero
* `hM0` – `M` is not negative
* `hσ` – the shares are not negative
* `hL` – `L` holds the error and the shares, rounded up
* `hv'` – `v'` is `v + L`, rounded

## Conclusion
* the exact sum and the shares are at most the raised sum
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =======================================  MAIN THEOREM  ======================================= --

theorem SumTree.sum_add_le_raised {ι κ : Type} {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {k N : ℕ}
    (hk : ((k : ℝ) + 4) * u ≤ 1 / 1024) {x : ι → ℝ} {s : SumTree ι} {v : ℝ}
    (hv : s.IsComputed u η x v) (hs : s.leaves.length ≤ k) (hN : s.leaves.length ≤ N) {y : κ → ℝ}
    {r : SumTree κ} {M : ℝ} (hM : r.IsComputed u η y M) (hy : ∀ i, 0 ≤ y i)
    (hr : r.leaves.length ≤ k + 4) (hR : r.leaves.length ≤ 4 * N)
    (hxy : (s.leaves.map fun i => |x i|).sum ≤ (r.leaves.map y).sum) {e σ L v' : ℝ}
    (he : 1023 / 1024 * (2 * (k + 4) * u * M + 4 * N * η) - η ≤ e) (hM0 : 0 ≤ M)
    (hσ : 0 ≤ σ)
    (hL : e + (1 + 2 * u) * σ ≤ L) (hv' : |v' - (v + L)| ≤ u * |v + L| + η) : -- --- CONCL ---
    (s.leaves.map x).sum + σ ≤ v' := by -- --- PROOF ---
  -- the least number that the rounding allows without the shares
  have key := SumTree.sum_le_raised (e := e) (v' := v + e - (u * |v + e| + η)) hu hη hk hv hs hN hM
    hy hr hR hxy he hM0 (by
      rw [show v + e - (u * |v + e| + η) - (v + e) = -(u * |v + e| + η) by ring, abs_neg,
        abs_of_nonneg (by positivity)])
  -- what comes on top of `e` pays for the shares and for its own rounding
  have hu1 : u ≤ 1 / 4096 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hu
    linarith
  have h1 : 0 ≤ L - e := by
    have : 0 ≤ (1 + 2 * u) * σ := by positivity
    linarith
  have h2 : u * |v + L| ≤ u * |v + e| + u * (L - e) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hu
    have := abs_add_le (v + e) (L - e)
    rwa [show v + e + (L - e) = v + L by ring, abs_of_nonneg h1] at this
  have h3 : σ ≤ (1 - u) * (L - e) := by
    have h4 := mul_le_mul_of_nonneg_left (by linarith : (1 + 2 * u) * σ ≤ L - e)
      (by linarith : 0 ≤ 1 - u)
    have h5 : 0 ≤ u * (1 - 2 * u) * σ :=
      mul_nonneg (mul_nonneg hu (by linarith)) hσ
    linarith
  have h6 := (abs_le.1 hv').1
  linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
