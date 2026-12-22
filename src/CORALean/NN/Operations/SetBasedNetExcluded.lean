module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# The polytopes that lower bounds exclude

[1, Eq. 8]: CORA.cpp's `aux_excluded_lower`. A polytope of another case counts as excluded.

## Inputs
* `K` – the rows per polytope
* `margin` – what a row's lower bound must exceed
* `pc` – the case of each polytope
* `lower` – the lower bounds, at place `p K + r`
* `c` – the set's case

## Output
* per polytope whether it is excluded

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {P : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The polytopes a set excludes: a row above `margin` (Eq. 8), or another case than `c`. -/
def SetBasedNet.excluded (K : ℕ) (margin : 𝕋) (pc : Fin P → ℕ) (lower : Array 𝕋) (c : ℕ) :
    List Bool :=
  (List.finRange P).map fun p =>
    (List.finRange K).any (fun r => ltStrict margin (lower.getD (p.val * K + r.val) zero)) ||
      pc p != c

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
