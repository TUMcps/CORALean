module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.AugmentTree
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ControlNetEnclose
public import CORALean.ContDynamics.NeurNetContrSys.Operations.Joint
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachNonlinFloat
public import CORALean.ContDynamics.NonlinearSys.Operations.DynModelFloat
public import CORALean.ContDynamics.Reach.Operations.Periods

@[expose] public section

/-!
# The closed loop of a plant given by dynamics trees and a controller given by its layers

What `neurNetContrSys.reach` of the oracle evaluates: `reachClosedLoopFloat` at the model of the
augmented trees (`dynModelFloat`, which refuses a box off the domain of an operation) and the joint
set of the controller's enclosure, over steps whose sizes add up to the period and to the horizon
exactly (`Reach.periods`).

## Inputs
* `p` – tuning of the elementary functions
* `f` – trees of the plant's components
* `N` – controller
* `U_ext` – external input zonotope
* `options` – reachability options of a step, its size replaced
* `dt` – control period
* `tFinal` – horizon
* `Δts` – step sizes of a whole period
* `last` – step sizes of the rest of the horizon
* `enlarge` – enlargement of the error, CORA's `1.1`
* `fuel` – iteration bound of each step's loop
* `step` – linear step
* `X₀` – initial zonotope

## Output
* the sets over and at the end of every step, a list per control period, or none
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float
open scoped CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m e : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def NeurNetContrSys.reachTreesFloat (p : ℕ) (f : Fin n → DynExpr 𝕋) (N : ControlNet 𝕋 n m)
    (U_ext : Zonotope (Vec 𝕋 e)) (options : LinearSys.ReachFloatOptions 𝕋) (dt tFinal : ℚ)
    (Δts last : List 𝕋) (enlarge : 𝕋) (fuel : ℕ) (step : NonlinearSys.LinearStep)
    (X₀ : Zonotope (Vec 𝕋 n)) :
    Option (List (List (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n)))) := do
  let fm := NonlinearSys.dynModelFloat p (n + m) e (NeurNetContrSys.augmentTree f m)
  let Δtss ← Reach.periods dt tFinal Δts last                       -- one list per period
  fm.reachClosedLoopFloat (NeurNetContrSys.joint (N.enclose (S := 𝒵[𝕋]))) U_ext options enlarge
    fuel step Δtss X₀

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
