module

public import CORALean.ContSet.Taylm.Float.Operations.RangeMul
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The second derivative of a polynomial over an interval

Horner's scheme on intervals, carrying the value, the derivative and the second derivative.

## Inputs
* `c` – coefficients, the constant first
* `X` – the interval

## Output
* an interval of `p''` over `X`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The sum of two intervals, rounded outward. -/
@[step_of evalPolySecond]
def step_add (a b : Interval 𝕋) : Interval 𝕋 := ⟨addDown a.inf b.inf, addUp a.sup b.sup⟩

/-- One step of Horner's scheme: the value, the derivative, the second derivative. -/
@[step_of evalPolySecond]
def step_horner (X : Interval 𝕋) (c : 𝕋) (v : Interval 𝕋 × Interval 𝕋 × Interval 𝕋) :
    Interval 𝕋 × Interval 𝕋 × Interval 𝕋 :=
  (step_add ⟨c, c⟩ (Taylm.rangeMul v.1 X), step_add v.1 (Taylm.rangeMul v.2.1 X),
    step_add (step_add v.2.1 v.2.1) (Taylm.rangeMul v.2.2 X))


-- =====================================  MAIN DEFINITION  ====================================== --

def evalPolySecond (c : Fin (n + 1) → 𝕋) (X : Interval 𝕋) : Interval 𝕋 :=
  let z : Interval 𝕋 := ⟨zero, zero⟩
  ((List.ofFn c).foldr (step_horner X) (z, z, z)).2.2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
