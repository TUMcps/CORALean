module

public import CORALean.ContSet.ConZonotope.Float.Operations.FourierMotzkinPasses
public import CORALean.ContSet.ConZonotope.Float.Theorems.FourierMotzkinPassOuter

@[expose] public section

/-!
# The iterated passes of Fourier-Motzkin enclose, with any sound cut

A point of the unit box that meets `C x ≤ d` stays in the bounds after every pass
(`ConZonotope.fourierMotzkinPass_outer`). [1, Prop. 3], applied `k` times.

## Inputs
* `cut` – the contraction of a box by a halfspace
* `C` – constraint matrix
* `d` – constraint offset
* `k` – number of passes
* `x` – point

## Hypotheses
* `hcut` – `cut` keeps every point of its box in its halfspace
* `hx` – `x` lies in the unit box
* `hC` – `x` satisfies every row `C x ≤ d`

## Conclusion
* `x` lies in the bounds after `k` passes

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {p q : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem ConZonotope.fourierMotzkinPasses_outer {cut : ConZonotope.HalfspaceCut 𝕋 q}
    (hcut : cut.KeepsHalfspace) (C : Mat 𝕋 p q) (d : Vec 𝕋 p) (k : ℕ) {x : Vec ℝ q}
    (hx : ∀ j, |x j| ≤ 1)
    (hC : ∀ i, ∑ j, toReal (C i j) * x j ≤ toReal (d i)) : -- --- CONCL ---
    x ∈ (ConZonotope.fourierMotzkinPasses cut C d k).toSet := by -- --- PROOF ---
  unfold ConZonotope.fourierMotzkinPasses
  induction k with
  | zero =>
    -- the unit box: its bounds read `-1` and `1`
    intro j
    show toReal (neg one) ≤ x j ∧ x j ≤ toReal (one : 𝕋)
    rw [toReal_neg, toReal_one]
    exact abs_le.1 (hx j)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ConZonotope.fourierMotzkinPass_outer hcut _ C d _ ih hC

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
