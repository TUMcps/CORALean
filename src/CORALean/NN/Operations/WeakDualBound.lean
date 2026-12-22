module

public import CORALean.NN.Operations.Basic

@[expose] public section

/-!
# The bound of weak duality on the box of the factors

For rows `C_r β ≤ d_r` and multipliers `λ_r ≥ 0`, every `β` in `[-1, 1]` that meets the rows has
`w β ≥ -|w + λ C|₁ - λ d`: CORA.cpp's `priv_dual_certificate`, in its order of operations. The
better of this bound and the one without rows, `-|w|₁`, is kept. The coefficients are known
between two floats.

## Inputs
* `w` – the coefficients of the form
* `rows` – the rows, each its multiplier, its coefficients and its offset

## Output
* a lower bound of the form
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def weakDualBound (w : Fin q → Bracket 𝕋) (rows : List (𝕋 × (Fin q → Bracket 𝕋) × 𝕋)) : 𝕋 :=
  let R := rows.toArray
  -- 1. the coefficients of the Lagrangian, `w + λ C`
  let s : Vector 𝕋 q := Vector.ofFn fun g =>
    (w g + Bracket.sum fun r : Fin R.size => Bracket.point R[r].1 * R[r].2.1 g).abs.hi
  -- 2. its least value on the box, and the form's own
  maximum (subDown (neg (sumUp s.get)) (sumUp fun r : Fin R.size => mulUp R[r].1 R[r].2.2))
    (neg (sumUp fun g => (w g).abs.hi))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
