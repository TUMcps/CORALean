module

public import CORALean.ContSet.Taylm.Float.Operations.RdivideLagrange
public import CORALean.ContSet.Taylm.Float.Theorems.ElemLagrangeOuter
public import CORALean.ContSet.Taylm.Float.Theorems.TimesMergedOuter

@[expose] public section

/-!
# The quotient by the signed Lagrange remainder: outer enclosure

Where `Taylm.rdivideLagrange` returns a model it encloses `f / g`: `Taylm.elemLagrange_outer` at `1
/ x` and the product.

## Inputs
* `p` – first tuning parameter
* `k` – second tuning parameter
* `T₁` – dividend
* `T₂` – divisor
* `f` – function `T₁` encloses
* `g` – function `T₂` encloses

## Hypotheses
* `h₁` – `T₁` encloses `f`
* `h₂` – `T₂` encloses `g`

## Conclusion
* every model returned encloses the quotient
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.rdivideLagrange_outer {p k : ℕ} {T₁ T₂ : Taylm 𝕋 n} {f g : Vec ℝ n → ℝ}
    (h₁ : T₁.Encloses f) (h₂ : T₂.Encloses g) :
    ∀ S ∈ T₁.rdivideLagrange p k T₂, S.Encloses fun t => f t / g t := by
  intro S hS
  obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp hS
  have := Taylm.timesMerged_outer T₁.maxOrder h₁ (Taylm.elemLagrange_outer h₂ R hR)
  simpa only [div_eq_mul_inv, Taylm.TaylorFunction.real] using this

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
