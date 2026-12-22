module

public import CORALean.ContSet.ConZonotope.Float.Definitions.HalfspaceCut
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.ContractHalfspace
public import CORALean.ContSet.Interval.Float.Operations.ContractHalfspaceRowSum
public import CORALean.ContSet.Interval.Float.Operations.Materialise

@[expose] public section

/-!
# `ConZonotope.fourierMotzkinPass`: [1, Prop. 3] with any cut and any order of the rows

One pass of [1, Prop. 3] on the box `B`: the intersection of what `cut` leaves of `B` for each row
of `rows`. A cut contracts a box by one halfspace; the two orders of CORA.cpp's
`fourier_motzkin_order` are two cuts, `"coralean"` `Interval.contractHalfspace` and `"cora"`
`Interval.contractHalfspaceRowSum`. The running box is stored after each row.

## Inputs
* `cut` – the contraction of a box by a halfspace
* `rows` – the rows, in the order of the eliminations
* `C` – constraint matrix
* `d` – constraint offset
* `B` – initial bounds

## Output
* the bounds of `⟨C, d⟩_H ∩ B`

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

variable {𝕋 : Type} [FloatOps 𝕋] {p q : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- One pass of [1, Prop. 3]: the row-wise cuts of `B`, intersected. -/
def ConZonotope.fourierMotzkinPass (cut : ConZonotope.HalfspaceCut 𝕋 q) (rows : List (Fin p))
    (C : Mat 𝕋 p q) (d : Vec 𝕋 p) (B : Interval (Vec 𝕋 q)) : Interval (Vec 𝕋 q) :=
  rows.foldl (fun J i => (J.intersection (cut B (C i) (d i))).materialise) B.materialise

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
