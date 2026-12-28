module

public import CORALean.ContSet.ConZonotope.Float.ConZonotope
public import CORALean.ContSet.Zonotope.Float.Operations.QuadMapTri

@[expose] public section

/-!
# `ConZonotope.quadMapTri`

CORA's `@conZonotope/quadMap` after its `rescale`: the zonotope's quadratic map
(`Zonotope.quadMapTri`, the squares, then the lower triangle of `M + Mᵀ` by columns) with the
constraints on the factors of the linear terms, the first column of that triangle. An error box
is made into generators by the zonotope's map; inequality rows are dropped.

## Inputs
* `Q` – quadratic form per output coordinate
* `cZ` – constrained zonotope

## Output
* constrained zonotope enclosing the quadratic image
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

/-- A constraint row on the first `h` factors as a row on the factors of the map of `N` operand
factors: on the columns `N, …, N + h - 1`, those of their linear terms. -/
@[step_of ConZonotope.quadMapTri]
def ConZonotope.step_quadRow {h K : ℕ} (N : ℕ) (a : Vec 𝕋 h) : Vec 𝕋 K := fun l =>
  if hl : N ≤ (l : ℕ) ∧ (l : ℕ) - N < h then a ⟨(l : ℕ) - N, hl.2⟩ else zero


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA's `quadMap` of a constrained zonotope on its stored factors.
Not the polytope's work (data): the equality rows move to the linear terms' columns. -/
def ConZonotope.quadMapTri (Q : Fin m → Mat 𝕋 n n) (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) :
    ConZonotope 𝕋 (Vec 𝕋 m) :=
  let Z₀ : Zonotope (Vec 𝕋 n) := ⟨cZ.h, cZ.c, cZ.G, cZ.I_error⟩
  let N := Z₀.absorbRoundingIfAny.h
  let Z := Zonotope.quadMapTri Q Z₀
  { h := Z.h
    c := Z.c
    G := Z.G
    P :=
      { m := 0, A := fun i => i.elim0, b := fun i => i.elim0
        me := cZ.P.me, Ae := fun r => ConZonotope.step_quadRow N (cZ.P.Ae r), be := cZ.P.be
        b_error := fun _ => zero, be_error := cZ.P.be_error
        I_error := ⟨fun _ => zero, fun _ => zero⟩ }
    I_error := Z.I_error }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
