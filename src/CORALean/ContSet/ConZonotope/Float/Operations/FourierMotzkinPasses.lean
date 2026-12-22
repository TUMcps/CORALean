module

public import CORALean.ContSet.ConZonotope.Float.Operations.FourierMotzkinPass

@[expose] public section

/-!
# `ConZonotope.fourierMotzkinPasses`

[1, Prop. 3] applied `k` times from the unit box, each pass over all rows with the cut `cut`
(`ConZonotope.fourierMotzkinPass`). CORA.cpp also stops when no bound moves; the passes after that
change nothing.

## Inputs
* `cut` – the contraction of a box by a halfspace
* `C` – constraint matrix
* `d` – constraint offset
* `k` – number of passes

## Output
* the bounds of `⟨C, d⟩_H ∩ [-1, 1]^q` after `k` passes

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

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {p q : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `k` passes over all rows from the unit box. -/
def ConZonotope.fourierMotzkinPasses (cut : ConZonotope.HalfspaceCut 𝕋 q) (C : Mat 𝕋 p q)
    (d : Vec 𝕋 p) (k : ℕ) : Interval (Vec 𝕋 q) :=
  (ConZonotope.fourierMotzkinPass cut (List.finRange p) C d)^[k]
    ⟨fun _ => neg one, fun _ => one⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
