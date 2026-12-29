module

public import CORALean.ContSet.SpectraShadow.Float.SpectraShadow
public import CORALean.Global.Float.Interfaces
public import CORALean.Global.LinProg.Certify.Operations.NegativeDirection
public import CORALean.Global.LinProg.Certify.Operations.RatBelow
public import CORALean.Global.StepOf

@[expose] public section

/-!
# What a dual matrix proves of a shadow, exactly

CORA.cpp's bound of `dᵀx` over a shadow with semidefinite blocks. A symmetric positive semi-definite
`Y` with `⟨Aₗ, Y⟩ = -dᵀGₗ` for every variable gives `dᵀx ≤ dᵀc + ⟨A₀, Y⟩`; with `⟨Aₗ, Y⟩ = 0` and
`⟨A₀, Y⟩ < 0` no variables solve the inequality. `Y` comes from the solver, repaired by the caller:
all of it is checked over the rationals, the definiteness by symmetric elimination
(`negativeDirection`), and the bound is rounded once.

## Inputs
* `S` – spectrahedral shadow
* `Y` – the dual matrix, row by row
* `d` – direction

## Output
* the certificate of the least value of `-dᵀx`: its lower bound and whether the shadow is empty
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `⟨A, Y⟩`, exactly. -/
@[step_of SpectraShadow.dualCertificate]
def SpectraShadow.step_inner {k : ℕ} (A : Mat 𝕋 k k) (Y : Matrix (Fin k) (Fin k) ℚ) : ℚ :=
  ∑ i, ∑ j, ToRat.toRat (A i j) * Y i j


-- =====================================  MAIN DEFINITION  ====================================== --

def SpectraShadow.dualCertificate (S : SpectraShadow 𝕋 (Vec 𝕋 n)) (Y : Array (Array ℚ))
    (d : Vec 𝕋 n) : LinProgCertificate 𝕋 :=
  let M : Matrix (Fin S.k) (Fin S.k) ℚ := fun i j => (Y.getD i #[]).getD j 0
  let psd := (∀ i j, M i j = M j i : Bool) && (negativeDirection M).isNone
  let value := step_inner S.A₀ M
  -- `⟨Aₗ, Y⟩ = -dᵀGₗ`, or zero, for every variable
  let bounds := psd && (List.finRange S.m).all fun l =>
    (step_inner (S.A l) M = -∑ i, ToRat.toRat (d i) * ToRat.toRat (S.G l i) : Bool)
  let empty := psd && (value < 0 : Bool) &&
    (List.finRange S.m).all fun l => (step_inner (S.A l) M = 0 : Bool)
  { lower := if bounds then
      LinProg.ratBelow (-(∑ i, ToRat.toRat (d i) * ToRat.toRat (S.c i)) - value) else none
    upper := none, point := none, empty }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
