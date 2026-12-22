module

public import CORALean.NN.Definitions.SetBasedNetAdamOptions
public import CORALean.Global.Float.Sqrt
public import CORALean.Global.StepOf

@[expose] public section

/-!
# One Adam step on slopes or multipliers

CORA.cpp's `priv_adam_slopes`: the two running means of the gradients, corrected for their start at
zero, and the step along their ratio, projected.

## Inputs
* `o` – the options
* `step` – the step's size
* `project` – the projection of the values: onto `[0, 1]` for slopes
* `t` – the step, from `0`
* `s` – the values per layer with their two means
* `g` – the gradients

## Output
* the values after the step and their means
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The natural number `m` as a float, by `m` exact additions of one. -/
@[step_of SetBasedNet.adamSlopes]
def SetBasedNet.step_natural : ℕ → 𝕋
  | 0 => zero
  | m + 1 => addUp (SetBasedNet.step_natural m) one


-- =====================================  MAIN DEFINITION  ====================================== --

def SetBasedNet.adamSlopes (o : SetBasedNet.AdamOptions 𝕋) (step : 𝕋) (project : 𝕋 → 𝕋) (t : ℕ)
    (s : List (Array 𝕋 × Array 𝕋 × Array 𝕋)) (g : List (Array 𝕋)) :
    List (Array 𝕋 × Array 𝕋 × Array 𝕋) :=
  -- 1. the decays `0.9`, `0.999` and the corrections `1 - 0.9ᵗ`, `1 - 0.999ᵗ`
  let b1 : 𝕋 := divUp (SetBasedNet.step_natural 9) (SetBasedNet.step_natural 10)
  let b2 : 𝕋 := divUp (SetBasedNet.step_natural 999) (SetBasedNet.step_natural 1000)
  let c1 := subUp one (o.beta1Pow.getD t zero)
  let c2 := subUp one (o.beta2Pow.getD t zero)
  List.zipWith (fun (α, m1, m2) g =>
    -- 2. the means of the gradients and of their squares
    let m1 := Array.ofFn fun i : Fin g.size =>
      addUp (mulUp (m1.getD i zero) b1) (mulUp g[i] (subUp one b1))
    let m2 := Array.ofFn fun i : Fin g.size =>
      addUp (mulUp (m2.getD i zero) b2) (mulUp (mulUp g[i] g[i]) (subUp one b2))
    -- 3. the step, projected
    let α := Array.ofFn fun i : Fin g.size => project (addUp (α.getD i zero)
      (mulUp (divUp (divUp (m1.getD i zero) c1)
        (addUp (sqrtUp 64 (divUp (m2.getD i zero) c2)) o.adamFloor)) step))
    (α, m1, m2)) s g

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
