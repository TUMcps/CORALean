module

public import CORALean.NN.Definitions.SetBasedNetEnclosesSharing
public import CORALean.NN.Definitions.Basic

@[expose] public section

/-!
# `SetBasedNet.EnclosesSharingRows`

`SetBasedNet.EnclosesSharing` with rows over the factors of the output set: the weights in `[-1, 1]`
at which `enclose X` holds `f z` also meet every row `a β ≤ e` of `rows X`. CORA's ReLU rows
`ReLU(x) ≥ 0`, `ReLU(x) ≥ x` are such rows, which [1, Prop. 2] cuts the factors by.

## Inputs
* `D` – the points it is asked at
* `enclose` – the enclosure of an input set
* `rows` – the rows of an input set, each its coefficients (zero beyond its size) and its offset
* `f` – the real network

## Output
* whether `enclose` encloses `f`, sharing the input's weights, with the rows holding at these

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The enclosure shares the input's weights, and the rows hold at them. -/
def SetBasedNet.EnclosesSharingRows (D : Vec ℝ n → Prop)
    (enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k))
    (rows : Zonotope (Vec 𝕋 n) → List (Array 𝕋 × 𝕋)) (f : Vec ℝ n → Vec ℝ k) : Prop :=
  ∀ (X : Zonotope (Vec 𝕋 n)) (β : ℕ → ℝ) (z : Vec ℝ n), (∀ j, |β j| ≤ 1) →
    X.ContainsAt (fun j => β j.1) z → D z → X.h ≤ (enclose X).h ∧ ∃ β' : ℕ → ℝ, (∀ j, |β' j| ≤ 1) ∧
      (∀ j < X.h, β' j = β j) ∧ (enclose X).ContainsAt (fun j => β' j.1) (f z) ∧
        SetBasedNet.RowsHoldAt (rows X) (enclose X).h β'

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
