module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf

@[expose] public section

/-!
# CROWN's step through a product with a plane per row

CORA.cpp's backward pass at a product `[a; b] ↦ [a ⊙ b; 0]` whose row reads each product by a plane
of its own, below where its entry is positive and above where it is negative. The constant gains
`Λ_a · o`, the row becomes `[Λ_a s_a; Λ_a s_b]`, rounded down, and what the rounding leaves is
charged at the largest operand (zero at nearest). One of the two parts of an entry is zero, so at
nearest the sums are CORA.cpp's.

## Inputs
* `L` – per product the slopes and the offset of a plane below
* `U` – the same of a plane above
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


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `v⁺ s + v⁻ t`, rounded down. -/
@[step_of productPlaneBackward]
def step_signedDown (v s t : 𝕋) : 𝕋 :=
  addDown (mulDown (maximum v zero) s) (mulDown (minimum v zero) t)

/-- `v⁺ s + v⁻ t`, rounded up. -/
@[step_of productPlaneBackward]
def step_signedUp (v s t : 𝕋) : 𝕋 :=
  addUp (mulUp (maximum v zero) s) (mulUp (minimum v zero) t)


-- =====================================  MAIN DEFINITION  ====================================== --

def productPlaneBackward (L U : Fin n → 𝕋 × 𝕋 × 𝕋) (l u Λ : Vec 𝕋 (n + n)) (c : 𝕋) :
    Vec 𝕋 (n + n) × 𝕋 :=
  -- 1. the constant gains the row times the offsets
  let c := addDown c (sumDown fun i => step_signedDown (Λ (Fin.castAdd n i)) (L i).2.2 (U i).2.2)
  -- 2. the row times the slopes, and what its rounding leaves
  let of (f : 𝕋 → 𝕋 → 𝕋 → 𝕋) : Vec 𝕋 (n + n) :=
    Fin.addCases (fun i => f (Λ (Fin.castAdd n i)) (L i).1 (U i).1)
      fun i => f (Λ (Fin.castAdd n i)) (L i).2.1 (U i).2.1
  let row := Vector.ofFn (of step_signedDown)
  let gap : Vec 𝕋 (n + n) := fun k => subUp (of step_signedUp k) (row.get k)
  (row.get, subDown c (dotUp gap fun k => maximum (absolute (l k)) (absolute (u k))))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
