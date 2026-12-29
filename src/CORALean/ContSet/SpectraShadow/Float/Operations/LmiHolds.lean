module

public import CORALean.ContSet.SpectraShadow.Float.SpectraShadow
public import CORALean.Global.LinProg.Certify.Operations.NegativeDirection
public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# Whether variables solve the matrix inequality of a shadow, exactly

`A₀ + ∑ βₗ Aₗ`, over the rationals from the stored entries, symmetric and positive semi-definite
(`negativeDirection`).

## Inputs
* `S` – spectrahedral shadow
* `β` – its variables

## Output
* whether they solve the inequality
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {α : Type}


-- =====================================  MAIN DEFINITION  ====================================== --

def SpectraShadow.lmiHolds (S : SpectraShadow 𝕋 α) (β : Fin S.m → ℚ) : Bool :=
  let A := Array.ofFn fun i => Array.ofFn fun j =>
    ToRat.toRat (S.A₀ i j) + ∑ l, β l * ToRat.toRat (S.A l i j)
  let M : Matrix (Fin S.k) (Fin S.k) ℚ := fun i j => (A.getD i #[]).getD j 0
  (∀ i j, M i j = M j i : Bool) && (negativeDirection M).isNone

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
