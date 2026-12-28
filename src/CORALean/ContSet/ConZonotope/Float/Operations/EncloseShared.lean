module

public import CORALean.ContSet.ConZonotope.Float.ConZonotope
public import CORALean.ContSet.HPolytope.Float.Operations.Eqs
public import CORALean.ContSet.Zonotope.Float.Operations.LinComb

@[expose] public section

/-!
# `ConZonotope.encloseShared`

CORA's `@conZonotope/enclose` of a set and its image, whose constraints are those of the set on the
common factors. `L` is the operand with the more generators, `S` the other, `Ae β = be` the
constraints on the factors of `S`. The generators are `Zonotope.linComb`'s in CORA's order: the
half sums, the half distance of the centers, the half differences, then the extra ones of `L`; the
constraints sit on the half sums.

## Inputs
* `L` – zonotope part of the operand with the more generators
* `S` – zonotope part of the other operand
* `Ae` – constraints on the common factors
* `be` – their offsets

## Hypotheses
* `hk` – `S.h ≤ L.h`

## Output
* constrained zonotope enclosing every segment between the two constrained sets
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n q a k : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The column of `linComb`'s `a + k + 1` generators that CORA's column `j` takes. -/
@[step_of ConZonotope.encloseShared]
def ConZonotope.step_sharedCol (_hk : k ≤ a) (j : Fin (a + k + 1)) : Fin (a + k + 1) :=
  if h₁ : (j : ℕ) < k then j
  else if h₂ : (j : ℕ) = k then ⟨a + k, by omega⟩
  else if h₃ : (j : ℕ) < 2 * k + 1 then ⟨a + ((j : ℕ) - k - 1), by omega⟩
  else ⟨k + ((j : ℕ) - (2 * k + 1)), by omega⟩


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The enclosure of the two sets that share the constraints `Ae β = be`. -/
def ConZonotope.encloseShared (L S : Zonotope (Vec 𝕋 n)) (hk : S.h ≤ L.h) (Ae : Mat 𝕋 q S.h)
    (be : Vec 𝕋 q) : ConZonotope 𝕋 (Vec 𝕋 n) :=
  let Z := Zonotope.linComb L S
  { h := L.h + S.h + 1
    c := Z.c
    G := fun j => Z.G (ConZonotope.step_sharedCol hk j)
    P := HPolytope.eqs (fun r j => if h : (j : ℕ) < S.h then Ae r ⟨j, h⟩ else zero) be
    I_error := Z.I_error }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
