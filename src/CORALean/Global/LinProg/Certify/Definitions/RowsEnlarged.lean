module

public import CORALean.Global.LinProg.Certify.Definitions.Basic
public import CORALean.Global.LinProg.HalfspaceCompact

@[expose] public section

/-!
# A set of halfspaces with its rows enlarged by a tolerance

A row `aᵀx ≤ b` counts in the units of its largest coefficient `‖a‖`: enlarged by `t` it is
`aᵀx ≤ b + t (max(‖a‖, |b|) + ‖a‖ ∑ⱼ |xⱼ|)`, what remains of it when its coefficients and its offset
are off by `t`, the offset relative to its size where that is larger than one. At `t = 0` it is the
row itself.

## Inputs
* `t` – the tolerance
* `H` – the rows of the polytope
* `n` – the number of coordinates

## Output
* the points that every row holds up to the tolerance, an equality both ways
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def HalfspaceRows.enlarged (t : ℝ) (H : HalfspaceRows 𝕋) (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i < H.A.size, rowValue (H.A.getD i #[]) x ≤ toReal (H.b.getD i zero) +
      t * LinProg.rowSlack (H.A.getD i #[]) (H.b.getD i zero) x) ∧
    ∀ i < H.Ae.size, |rowValue (H.Ae.getD i #[]) x - toReal (H.be.getD i zero)| ≤
      t * LinProg.rowSlack (H.Ae.getD i #[]) (H.be.getD i zero) x}

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
