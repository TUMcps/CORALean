module

public import CORALean.ContDynamics.NonlinearSysDT.Operations.LinErrorFloat

@[expose] public section

/-!
# Where the abstraction error is found, the model holds at the point

`linErrorFloat` asks the model at the expansion point first, so a step that succeeds may read the
field and its derivatives there.

## Inputs
* `fm` – float model with third derivatives
* `κ` – tensor order
* `oe` – order the deviations are reduced to for the quadratic map
* `ρ` – order of the result
* `A` – center of the state Jacobian
* `B` – center of the input Jacobian
* `xs` – state expansion point
* `us` – input expansion point
* `Zx` – the states' deviations from the point
* `Zu` – the inputs' deviations from the point
* `E` – the error

## Hypotheses
* `hE` – the error was found

## Conclusion
* the model holds at the point
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSysDT.linErrorFloat_dom {fm : NonlinearSys.FloatThirdModel 𝕋 n m} {κ oe ρ : ℕ}
    {A : Mat 𝕋 n n} {B : Mat 𝕋 n m} {xs : Vec 𝕋 n} {us : Vec 𝕋 m} {Zx : Zonotope (Vec 𝕋 n)}
    {Zu : Zonotope (Vec 𝕋 m)} {E : Zonotope (Vec 𝕋 n)}
    (hE : E ∈ NonlinearSysDT.linErrorFloat fm κ oe ρ A B xs us Zx Zu) : -- --- CONCL ---
    fm.dom (Interval.point xs) (Interval.point us) = true := by -- --- PROOF ---
  by_contra hD
  simp [NonlinearSysDT.linErrorFloat, hD] at hE

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
