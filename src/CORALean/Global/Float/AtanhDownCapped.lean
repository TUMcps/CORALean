module

public import CORALean.Global.Float.Atanh

@[expose] public section

/-!
# The inverse tangent hyperbolicus from below, for every argument

`atanhDown` asks for an argument that its logarithm's range allows. Capped at `1 - 2⁻⁵²` and floored
at zero, and with zero as the answer where `1 + x` is not certified positive, every argument that is
not above the real one is allowed.

## Inputs
* `k` – the logarithm's steps
* `s` – the argument, any float
* `r` – the real argument

## Hypotheses
* `hs` – the argument is not above it
* `h₀` – it is not negative
* `h₁` – it is below one

## Conclusion
* the value is not above the real one's
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋]


/-- `artanh` from below at the argument moved into `[0, 1 - 2⁻⁵²]`. -/
def atanhDownCapped (k : ℕ) (s : 𝕋) : 𝕋 :=
  let x := minimum (subDown one (half^[52] one)) (maximum zero s)
  if ltStrict zero (subDown one (neg x)) = true then atanhDown 64 k x else zero

variable [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `2⁻ʲ` is exactly what `j` halvings of one leave. -/
private theorem aux_toReal_halfIter (j : ℕ) : toReal (half^[j] (one : 𝕋)) = 1 / 2 ^ j := by
  induction j with
  | zero => simp [toReal_one]
  | succ j ih => rw [Function.iterate_succ_apply', toReal_half, ih, pow_succ]; field_simp


-- =======================================  MAIN THEOREM  ======================================= --

theorem atanhDownCapped_le (k : ℕ) (s : 𝕋) {r : ℝ} (hs : toReal s ≤ r) (h₀ : 0 ≤ r)
    (h₁ : r < 1) : -- --- CONCL ---
    toReal (atanhDownCapped k s) ≤ Real.artanh r := by -- --- PROOF ---
  unfold atanhDownCapped
  dsimp only
  split_ifs with hg
  · -- the capped argument is not above the real one and inside `(-1, 1)`
    set x := minimum (subDown one (half^[52] one)) (maximum zero s) with hx
    have hxs : toReal x ≤ r := by
      rw [hx, toReal_minimum, toReal_maximum, toReal_zero]
      exact (min_le_right _ _).trans (max_le h₀ hs)
    -- the cap leaves `1 - x` at least `2⁻⁵²`
    have hcap : toReal (subDown (one : 𝕋) (half^[52] one)) ≤ 1 - 1 / 2 ^ 52 := by
      have := subDown_le_sub (one : 𝕋) (half^[52] one)
      rwa [toReal_one, aux_toReal_halfIter] at this
    have hxc : toReal x ≤ 1 - 1 / 2 ^ 52 := by
      rw [hx, toReal_minimum]; exact le_trans (min_le_left _ _) hcap
    -- the guard puts `x` inside `(-1, 1)`
    have hneg : 0 < toReal (subDown one (neg x)) := by
      have := toReal_lt_of_ltStrict hg
      rwa [toReal_zero] at this
    have hneg' : -1 < toReal x := by
      have := subDown_le_sub (one : 𝕋) (neg x)
      rw [toReal_one, toReal_neg] at this
      linarith
    -- so `atanhDown` applies, its ratio being at most `2⁵³ ≤ 2⁶³`
    have hA := atanhDown_le 64 k x (by linarith [show (0 : ℝ) < 1 / 2 ^ 52 by positivity])
      hneg (fun hx0 => by
        rw [div_le_iff₀ (by linarith [show (0 : ℝ) < 1 / 2 ^ 52 by positivity])]
        have : (1 : ℝ) / 2 ^ 52 * 2 ^ 63 = 2 ^ 11 := by norm_num
        nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ^ 52 ≤ 1 - toReal x by linarith)
          (show (0 : ℝ) ≤ 2 ^ 63 by positivity)])
    exact hA.trans (Real.artanh_le_artanh hneg' h₁ hxs)
  · rw [toReal_zero]; exact Real.artanh_nonneg h₀

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
