module

public import CORALean.ContSet.ConPolyZono.Float.ConPolyZono
public import CORALean.ContSet.Ellipsoid.Float.Ellipsoid
public import CORALean.ContSet.Ellipsoid.Float.Operations.GeneratorColumnsCora
public import CORALean.ContSet.Interval.Float.Operations.Basic

@[expose] public section

/-!
# `Ellipsoid.conPolyZonoCora`

CORA.cpp's `Ellipsoid::con_poly_zono` in its order, so that a run at the round-to-nearest scalar is
CORA.cpp's bit for bit on its lean backend: the center `q`, the generator columns
`Ellipsoid.generatorColumnsCora U s`, generator `j` on factor `j` alone, a last factor `β` unused
by the generators, and the one constraint `-β/2 + Σ αⱼ² = 1/2` with the monomial `β` first and the
squares `αⱼ²` after it. No independent generators. `Ellipsoid.conPolyZono` is the sound form, with
a certified factor of `Q` and the monomials in the other order.

## Inputs
* `E` – ellipsoid
* `U` – the left singular vectors of its shape matrix
* `s` – its singular values

## Output
* the constrained polynomial zonotope of `E`
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The exponents of the constraint: monomial `0` is `β` (factor `n`), monomial `j + 1` is `αⱼ²`. -/
@[step_of Ellipsoid.conPolyZonoCora]
def Ellipsoid.step_constraintExpCora (k j : Fin (n + 1)) : ℕ :=
  if j.val = 0 then (if k.val = n then 1 else 0) else (if k.val + 1 = j.val then 2 else 0)


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.conPolyZonoCora (E : Ellipsoid 𝕋 n) (U : Mat 𝕋 n n) (s : Vec 𝕋 n) :
    ConPolyZono 𝕋 (Vec 𝕋 n) :=
  -- 1. the generators, one per factor
  let G := Ellipsoid.generatorColumnsCora U s
  -- 2. the set with the constraint `-β/2 + Σ αⱼ² = 1/2`
  { p := n + 1
    h := n
    qI := 0
    c := E.q
    G := fun l i => G i l
    E := fun k l => if k.val = l.val then 1 else 0
    GI := Fin.elim0
    cons := ⟨1, n + 1, fun _ j => if j.val = 0 then neg (half one) else one,
      Ellipsoid.step_constraintExpCora, fun _ => half one, fun _ => zero, fun _ => .eq,
      Interval.unit (n + 1)⟩
    cons_eq := fun _ => rfl
    cons_dom := rfl
    I_error := E.I_error }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
