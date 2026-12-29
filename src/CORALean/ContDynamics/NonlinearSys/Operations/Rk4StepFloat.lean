module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# One step of the classical Runge-Kutta method

`x + h/6 (k₁ + 2 k₂ + 2 k₃ + k₄)` for `x' = f(x)`, the slopes and their weighted mean in CORA.cpp's
order of the operations.

## Inputs
* `f` – slope, `none` where it cannot be evaluated
* `h` – size of the step
* `x` – state

## Output
* the state after the step, `none` if a slope is missing
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- One integration step of size `h`. -/
def NonlinearSys.rk4StepFloat (f : Vector 𝕋 n → Option (Vector 𝕋 n)) (h : 𝕋) (x : Vector 𝕋 n) :
    Option (Vector 𝕋 n) := do
  let two : 𝕋 := addUp one one
  let six : 𝕋 := addUp two (addUp two two)
  -- `x + k s`, entry by entry
  let at_ := fun (k : Vector 𝕋 n) (s : 𝕋) =>
    Vector.ofFn fun i : Fin n => addUp x[i] (mulUp k[i] s)
  -- the four slopes
  let k₁ ← f x
  let k₂ ← f (at_ k₁ (divUp h two))
  let k₃ ← f (at_ k₂ (divUp h two))
  let k₄ ← f (at_ k₃ h)
  -- their weighted mean
  pure (at_ (Vector.ofFn fun i : Fin n =>
    addUp (addUp (addUp k₁[i] (mulUp k₂[i] two)) (mulUp k₃[i] two)) k₄[i]) (divUp h six))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
