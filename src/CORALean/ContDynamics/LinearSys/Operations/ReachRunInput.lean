module

public import CORALean.ContDynamics.LinearSys.Operations.ReachRunNear
public import CORALean.ContSet.Zonotope.Float.Operations.MoveCenter

@[expose] public section

/-!
# The reachable sets of the first steps under the inputs `B (u + U)`

CORA.cpp's `init_reach` and `post` with the input map: the center of `U` moves into `u`
(`Zonotope.moveCenter`), then `B` maps both, then the steps run (`LinearSys.reachRunNear`).

## Inputs
* `sys` – linear system
* `B` – input map
* `Δt` – step size
* `η` – Taylor order
* `e` – stored exponential of the step
* `ρ` – zonotope order
* `wf` – whether the algorithm is wrapping-free
* `X` – start set
* `U` – input set
* `u` – constant input, `none` for zero
* `k` – number of later steps

## Output
* steps in their order, `none` where `LinearSys.reachRunNear` refuses
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def LinearSys.reachRunInput (sys : LinearSys 𝕋 n) (B : Mat 𝕋 n m) (Δt : 𝕋) (η : ℕ) (e : Mat 𝕋 n n)
    (ρ : ℕ) (wf : Bool) (X : Zonotope (Vec 𝕋 n)) (U : Zonotope (Vec 𝕋 m)) (u : Option (Vec 𝕋 m))
    (k : ℕ) : Option (List (LinearSys.ReachStepNear 𝕋 n)) :=
  let r := U.moveCenter u
  sys.reachRunNear Δt η e ρ wf X (Zonotope.mtimes B r.1).materialise
    (r.2.map fun v => (Zonotope.mtimes B (Zonotope.point v)).materialise) k

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
