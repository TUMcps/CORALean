module

public import CORALean.ContSet.Ellipsoid.Float.Operations.PlusWithin

@[expose] public section

/-!
# `Ellipsoid.plus`

The Minkowski sum of two ellipsoids is not an ellipsoid, so this encloses it with the free parameter
every enclosure carries: the shape `s₁² Q₁ + s₂² Q₂` at two scalings with `1/s₁² + 1/s₂² ≤ 1`, which
Kurzhanski and Varaiya's `l` meets with equality. The pair is a hypothesis the caller discharges.

The squares enter as brackets of their roundings (`plusWithin`).

## Inputs
* `s₁` – scaling of `E₁`
* `s₂` – scaling of `E₂`
* `E₁` – first ellipsoid
* `E₂` – second ellipsoid

## Output
* ellipsoid enclosing the Minkowski sum of `E₁` and `E₂`
-/

-- Authors:       Claude Opus 5, Claude Opus 5.5
-- Written:       02-September-2026
-- Last update:   27-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.plus (s₁ s₂ : 𝕋) (E₁ E₂ : Ellipsoid 𝕋 n) : Ellipsoid 𝕋 n :=
  Ellipsoid.plusWithin ⟨mulDown s₁ s₁, mulUp s₁ s₁⟩ ⟨mulDown s₂ s₂, mulUp s₂ s₂⟩ E₁ E₂

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
