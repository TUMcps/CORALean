module

public import CORALean.ContSet.Taylm.Float.Operations.ElemLagrange
public import CORALean.ContSet.Taylm.Float.Theorems.ComposeLagrangeOuter

@[expose] public section

/-!
# An elementary function by its signed Lagrange remainder: outer enclosure

Where `Taylm.elemLagrange` returns a model it encloses `fn ∘ f`, for every function it serves:
`sin`, `cos`, `tan`, `exp`, `log`, `asin`, `acos`, `atan`, `sinh`, `cosh`, `tanh`, `sqrt` and `1 /
x`.

## Inputs
* `p` – first tuning parameter
* `k` – second tuning parameter
* `fn` – elementary function
* `T` – Taylor model
* `f` – function `T` encloses

## Hypotheses
* `h` – `T` encloses `f`

## Conclusion
* every model returned encloses `fn ∘ f`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.elemLagrange_outer {p k : ℕ} {fn : Taylm.TaylorFunction} {T : Taylm 𝕋 n}
    {f : Vec ℝ n → ℝ} (h : T.Encloses f) :
    ∀ S ∈ T.elemLagrange p k fn, S.Encloses fun t => fn.real (f t) := by
  intro S hS
  obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp hS
  exact Taylm.composeLagrange_outer h R hR

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
