module

public import CORALean.ContSet.PolyZonotope.Float.Definitions.ContainsAt

@[expose] public section

/-!
# A polynomial zonotope that keeps the generators of another in front

`Y` tracks `f` over `X` when `Y` has as many dependent generators as `X` and at least its
independent ones, and a point `x` of `X` at the factor values `a`, `β` is mapped to a point `f x` of
`Y` at values that give each dependent generator the same monomial and begin with `β`. It is
`Zonotope.Tracks` for polynomial zonotopes: a set built from `X` and from its image shares the
dependence of the one on the other.

## Inputs
* `X` – polynomial zonotope
* `Y` – image of the polynomial zonotope
* `f` – map

## Output
* proposition that the image tracks the map over the polynomial zonotope
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def PolyZonotope.Tracks (X : PolyZonotope (Vec 𝕋 n)) (Y : PolyZonotope (Vec 𝕋 m))
    (f : Vec ℝ n → Vec ℝ m) : Prop :=
  ∃ (hh : X.h = Y.h) (hq : X.q ≤ Y.q), ∀ (a : Fin X.p → ℝ) (β : Fin X.q → ℝ) (x : Vec ℝ n),
    (∀ k, |a k| ≤ 1) → X.ContainsAt a β x →
      ∃ (a' : Fin Y.p → ℝ) (γ : Fin Y.q → ℝ), (∀ k, |a' k| ≤ 1) ∧
        (∀ l, Real.PolyZonotope.monomial Y.E a' (Fin.cast hh l) =
          Real.PolyZonotope.monomial X.E a l) ∧
        (∀ j, γ (Fin.castLE hq j) = β j) ∧ Y.ContainsAt a' γ (f x)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
