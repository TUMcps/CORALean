module

public import CORALean.NN.Layers.Operations.SoftmaxSumBounds
public import CORALean.NN.Layers.Theorems.WidenedImageEncloses

@[expose] public section

/-!
# The bounds of a softmax's sums are sound

Each `e^{d_j}`, `l_j ≤ d_j ≤ u_j`, lies in `[expDown l_j, expUp u_j]`, within the stored radius
of the stored middle (half the width, plus the middle's rounding). So `W e + b` is the center's
image plus `W (e - m)`, at most `|W| ρ` in magnitude, and the center's image lies between its two
roundings. The half-width pays `r`, the margin (not negative) and the gap of the two roundings.

## Inputs
* `k` – the exponential's reduction depth
* `w` – the margin's factor
* `W` – the sum layer's weights
* `b` – the sum layer's bias
* `l` – the lower bounds of the arguments
* `u` – the upper bounds of the arguments
* `d` – the arguments
* `i` – the row

## Hypotheses
* `hw` – the factor is not negative
* `hl` – the arguments are above `l`
* `hu` – the arguments are below `u`
* `hk` – `u` is within `expUp`'s range

## Conclusion
* every sum `∑ⱼ Wᵢⱼ e^{d_j} + bᵢ` lies in the box
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       23-November-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {m n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem softmaxSumBounds_encloses (k : ℕ) {w : 𝕋} (hw : 0 ≤ toReal w) (W : Mat 𝕋 m n)
    (b : Vec 𝕋 m) (l u : Vec 𝕋 n) {d : Vec ℝ n} (hl : ∀ j, toReal (l j) ≤ d j)
    (hu : ∀ j, d j ≤ toReal (u j)) (hk : ∀ j, toReal (u j) ≤ 2 ^ k / 2)
    (i : Fin m) : -- --- CONCL ---
    let I := softmaxSumBounds k w W b l u
    let v := ∑ j, toReal (W i j) * Real.exp (d j) + toReal (b i)
    toReal (I.inf i) ≤ v ∧ v ≤ toReal (I.sup i) := by -- --- PROOF ---
  -- the image of the box of the exponentials
  exact widenedImage_encloses hw W b _ _
    (fun j => (expDown_le k (l j)).trans (Real.exp_le_exp.2 (hl j)))
    (fun j => (Real.exp_le_exp.2 (hu j)).trans (le_expUp k (u j) (hk j))) i

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
