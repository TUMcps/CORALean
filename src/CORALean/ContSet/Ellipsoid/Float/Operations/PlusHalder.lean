module

public import CORALean.ContSet.Ellipsoid.Float.Operations.BoxRadius
public import CORALean.ContSet.Ellipsoid.Float.Operations.CenterResidual
public import CORALean.ContSet.Ellipsoid.Float.Operations.PlusWithin
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `Ellipsoid.plusHalder`

CORA's `plus(E, E2, 'outer:halder')`: a point only shifts the other set, in one dimension the
radii add, and otherwise the shape is Halder's `(1 + 1/β) Q₁ + (1 + β) Q₂`. The weight `β` is an
argument: CORA's loop computes the one of least trace from the eigenvalues of `Q₁⁻¹ Q₂`, and every
positive one gives an enclosure.

## Inputs
* `β` – weight of the enclosure
* `E₁` – first ellipsoid
* `E₂` – second ellipsoid

## Output
* ellipsoid enclosing the Minkowski sum of `E₁` and `E₂`
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether every entry of the shape matrix is zero. -/
@[step_of Ellipsoid.plusHalder]
def Ellipsoid.step_halderIsPoint (E : Ellipsoid 𝕋 n) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    le (E.Q i j) zero && le zero (E.Q i j)

/-- The sum with the shape matrix `Q`: the centers add, their rounding in the box. -/
@[step_of Ellipsoid.plusHalder]
def Ellipsoid.step_halderWith (Q : Mat 𝕋 n n) (E₁ E₂ : Ellipsoid 𝕋 n) : Ellipsoid 𝕋 n :=
  { Q := Q
    q := fun i => addDown (E₁.q i) (E₂.q i)
    I_error := (E₁.I_error.plus E₂.I_error).plus (Ellipsoid.centerResidual E₁.q E₂.q) }


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.plusHalder (β : 𝕋) (E₁ E₂ : Ellipsoid 𝕋 n) : Ellipsoid 𝕋 n :=
  -- a point adds exactly, up to the center's rounding
  if E₂.step_halderIsPoint then Ellipsoid.step_halderWith E₁.Q E₁ E₂
  else if E₁.step_halderIsPoint then Ellipsoid.step_halderWith E₂.Q E₁ E₂
  -- in one dimension the radii add
  else if n = 1 then
    let r : Vec 𝕋 n := fun i => addUp (E₁.boxRadius 64 i) (E₂.boxRadius 64 i)
    Ellipsoid.step_halderWith (fun i _ => mulUp (r i) (r i)) E₁ E₂
  -- otherwise Halder's shape
  else Ellipsoid.plusWithin ⟨addDown one (divDown one β), addUp one (divUp one β)⟩
    ⟨addDown one β, addUp one β⟩ E₁ E₂

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
