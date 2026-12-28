module

public import CORALean.ContSet.ConZonotope.Float.ConZonotope
public import CORALean.ContSet.Zonotope.Float.Operations.CubMap

@[expose] public section

/-!
# The cubic map of a constrained zonotope as CORA.cpp computes it

`cubMap.m` for one set: the zonotope's map of the center and the generators, one generator per
monomial. The linear monomials are the first ones, so the equality constraints keep their rows
and are padded with zeros. `ConZonotope.cubMap` computes the same set with a generator per ordered
triple.

## Inputs
* `T` – cubic tensor
* `cZ` – constrained zonotope

## Output
* constrained zonotope enclosing `{ (xᵀ T x) * x | x ∈ cZ }`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- A constraint row padded with zeros to the factors of the result. -/
@[step_of ConZonotope.cubMapMerged]
def ConZonotope.step_padRow {h K : ℕ} (a : Vec 𝕋 h) : Vec 𝕋 K := fun l =>
  if hl : (l : ℕ) < h then a ⟨l, hl⟩ else zero


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA's `cubMap` of one constrained zonotope on its stored factors.
Not the polytope's work (data): the equality rows are padded to the new generators. -/
def ConZonotope.cubMapMerged (T : Fin m → Fin n → Mat 𝕋 n n) (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) :
    ConZonotope 𝕋 (Vec 𝕋 m) :=
  let Z := Zonotope.cubMap T ⟨cZ.h, cZ.c, cZ.G, cZ.I_error⟩
  { h := Z.h
    c := Z.c
    G := Z.G
    P :=
      { m := 0, A := fun i => i.elim0, b := fun i => i.elim0
        me := cZ.P.me, Ae := fun r => ConZonotope.step_padRow (cZ.P.Ae r), be := cZ.P.be
        b_error := fun _ => zero, be_error := cZ.P.be_error
        I_error := ⟨fun _ => zero, fun _ => zero⟩ }
    I_error := Z.I_error }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
