module

public import CORALean.ContDynamics.NonlinDASys.Definitions.LoopStep
public import CORALean.ContDynamics.NonlinearSys.Operations.AffinePullbackFloat

@[expose] public section

/-!
# `NonlinDASys.algModel`: the float model with the constraint added to the flow

With `y = y✱ - S (x - x✱) + w`, the model of `(f - M g, -N g)` over the states `(x, w)`, the model
of `(f, g)` over `(x, y)` in new coordinates (`affinePullback`). On a solution the first part is the
flow; at the point of the linearization it hardly depends on `w`.

## Inputs
* `fm` – float model of `(f, g)` over `(x, y)`
* `P` – point and matrices of the linearization

## Output
* the model over `(x, w)`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n p m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The model of `(f - M g, -N g)` over the states `(x, w)`, `y = y✱ - S (x - x✱) + w`. -/
def NonlinDASys.algModel (fm : NonlinearSys.FloatHessModel 𝕋 (n + p) m)
    (P : NonlinDASys.LoopPoint 𝕋 n p) : NonlinearSys.FloatHessModel 𝕋 (n + p) m :=
  fm.affinePullback
    (Fin.append (fun i => Fin.append (fun j => if i = j then one else zero) (-P.M i))
      fun i => Fin.append (fun _ => zero) (-P.N i))                 -- [I, -M; 0, -N]
    (Fin.append (fun i => Fin.append (fun j => if i = j then one else zero) fun _ => zero)
      fun i => Fin.append (-P.S i) fun j => if i = j then one else zero)  -- [I, 0; -S, I]
    (Fin.append P.xs P.ys) (Fin.append P.xs fun _ => zero)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
