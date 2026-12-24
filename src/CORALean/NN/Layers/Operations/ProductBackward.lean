module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# CROWN's step through a product layer

CORA.cpp's backward pass at a product `[a; b] ↦ [a ⊙ b; 0]` whose line `m_a a + m_b b` misses the
product by at least `bl` and at most `bu`. The constant gains `Λ⁺ · bl`, then `Λ⁻ · bu`. The row
goes through the transposed slope to `[m_a Λ_a; m_b Λ_a]` (`priv_slope_times_t`), rounded down, and
what the rounding leaves is charged at the largest operand (zero at nearest).

## Inputs
* `m` – slopes `[m_a; m_b]` of the line
* `bl` – lower offsets
* `bu` – upper offsets
* `l` – lower ends of the operands
* `u` – upper ends of the operands
* `Λ` – row on the outputs
* `c` – constant of the row

## Output
* the row on the operands and its constant
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def productBackward (m bl bu l u Λ : Vec 𝕋 (n + n)) (c : 𝕋) : Vec 𝕋 (n + n) × 𝕋 :=
  -- 1. the constant gains the lower offsets of the rows above zero and the upper ones below
  let p : Vec 𝕋 (n + n) := fun i => maximum (Λ i) zero
  let q : Vec 𝕋 (n + n) := fun i => minimum (Λ i) zero
  let c := addDown (addDown c (dotDown p bl)) (dotDown q bu)
  -- 2. the row through the transposed slope, `[m_a Λ_a; m_b Λ_a]`, and what its rounding leaves
  let g : Vec 𝕋 (n + n) := Fin.addCases (fun i => Λ (Fin.castAdd n i)) fun i => Λ (Fin.castAdd n i)
  let row := Vector.ofFn fun k => mulDown (m k) (g k)
  let gap : Vec 𝕋 (n + n) := fun k => subUp (mulUp (m k) (g k)) (row.get k)
  (row.get, subDown c (dotUp gap fun k => maximum (absolute (l k)) (absolute (u k))))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
