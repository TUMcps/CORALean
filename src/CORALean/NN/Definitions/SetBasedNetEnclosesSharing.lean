module

public import CORALean.ContSet.Zonotope.Float.Definitions.ContainsAt

@[expose] public section

/-!
# `SetBasedNet.EnclosesSharing`

A zonotope enclosure `enclose` of a network `f` that keeps the factors of its input, as CORA.cpp's
`ZonoNet::forward` does and [1, Prop. 2] needs: a point `z` of an input set `X` at weights `β` in
`[-1, 1]` has its output `f z` in `enclose X` at weights in `[-1, 1]` whose first entries are `β`,
and `enclose X` has at least the generators of `X`. The refinement reads the factors of the output
set as those of the input.

## Inputs
* `D` – the points it is asked at: those on the sides that an open box remembers, or all
* `enclose` – the enclosure of an input set
* `f` – the real network

## Output
* whether `enclose` encloses `f`, sharing the input's weights

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def SetBasedNet.EnclosesSharing (D : Vec ℝ n → Prop)
    (enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k)) (f : Vec ℝ n → Vec ℝ k) : Prop :=
  ∀ (X : Zonotope (Vec 𝕋 n)) (β : ℕ → ℝ) (z : Vec ℝ n), (∀ j, |β j| ≤ 1) →
    X.ContainsAt (fun j => β j.1) z → D z → X.h ≤ (enclose X).h ∧ ∃ β' : ℕ → ℝ, (∀ j, |β' j| ≤ 1) ∧
      (∀ j < X.h, β' j = β j) ∧ (enclose X).ContainsAt (fun j => β' j.1) (f z)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
