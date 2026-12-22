module

public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# The zonotope of a box with generators for some of its entries

The center `c`, a generator `ρ_i e_i` for each entry `i` of a list, and the other radii in the error
box, CORA's interval center: CORA.cpp's `input_zonotope` at its input generators, and the errors of
a layer at its slots.

## Inputs
* `own` – the entries with a generator, in the generators' order
* `c` – the box's center
* `ρ` – its radii

## Output
* the zonotope of the box
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Zonotope.ofRadii (own : List (Fin n)) (c ρ : Vector 𝕋 n) : Zonotope (Vec 𝕋 n) :=
  let rest := Vector.ofFn fun i => if i ∈ own then zero else ρ.get i
  { h := own.length
    c := fun i => c.get i
    G := fun g i => if own.get g = i then ρ.get i else zero
    I_error := ⟨-fun i => rest.get i, fun i => rest.get i⟩ }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
