module

public import CORALean.ContDynamics.NonlinearSys.Definitions.FloatHessModel
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A float model with some of its states read as inputs

From a model of `f(z, u)` with the states `z = (x, w)` the model of the first components of
`f((x, w), v)` as a field in `x` alone with the inputs `(w, v)`. Every box is the one of the model
over `(X × W) × V`, its rows those of `x` and its columns regrouped: nothing is rounded.

## Inputs
* `fm` – float model with Hessians

## Output
* the model of the states kept
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n p m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The box `X × W` of the states, from `X` and the first `p` inputs. -/
@[step_of NonlinearSys.FloatHessModel.statesToInputs]
def NonlinearSys.step_innerStates (X : Interval (Vec 𝕋 n)) (V : Interval (Vec 𝕋 (p + m))) :
    Interval (Vec 𝕋 (n + p)) :=
  ⟨Fin.append X.inf fun i => V.inf (Fin.castAdd m i),
    Fin.append X.sup fun i => V.sup (Fin.castAdd m i)⟩

/-- The box of the last `m` inputs. -/
@[step_of NonlinearSys.FloatHessModel.statesToInputs]
def NonlinearSys.step_innerInputs (V : Interval (Vec 𝕋 (p + m))) : Interval (Vec 𝕋 m) :=
  ⟨fun i => V.inf (Fin.natAdd p i), fun i => V.sup (Fin.natAdd p i)⟩


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The model of the first `n` components in the first `n` states, the other states as inputs. -/
def NonlinearSys.FloatHessModel.statesToInputs (fm : NonlinearSys.FloatHessModel 𝕋 (n + p) m) :
    NonlinearSys.FloatHessModel 𝕋 n (p + m) where
  f X V :=
    let F := fm.f (NonlinearSys.step_innerStates X V) (NonlinearSys.step_innerInputs V)
    ⟨fun i => F.inf (Fin.castAdd p i), fun i => F.sup (Fin.castAdd p i)⟩
  jacX X V :=
    let J := fm.jacX (NonlinearSys.step_innerStates X V) (NonlinearSys.step_innerInputs V)
    ⟨fun i j => J.inf (Fin.castAdd p i) (Fin.castAdd p j),
      fun i j => J.sup (Fin.castAdd p i) (Fin.castAdd p j)⟩
  -- the columns of `w`, then those of the inputs
  jacU X V :=
    let J := fm.jacX (NonlinearSys.step_innerStates X V) (NonlinearSys.step_innerInputs V)
    let Ju := fm.jacU (NonlinearSys.step_innerStates X V) (NonlinearSys.step_innerInputs V)
    ⟨fun i => Fin.append (fun j => J.inf (Fin.castAdd p i) (Fin.natAdd n j))
        (Ju.inf (Fin.castAdd p i)),
      fun i => Fin.append (fun j => J.sup (Fin.castAdd p i) (Fin.natAdd n j))
        (Ju.sup (Fin.castAdd p i))⟩
  -- the same variables in the same order, grouped otherwise
  hess X V i :=
    let H := fm.hess (NonlinearSys.step_innerStates X V) (NonlinearSys.step_innerInputs V)
      (Fin.castAdd p i)
    let e := Fin.cast (Nat.add_assoc n p m).symm
    ⟨fun a b => H.inf (e a) (e b), fun a b => H.sup (e a) (e b)⟩
  dom X V := fm.dom (NonlinearSys.step_innerStates X V) (NonlinearSys.step_innerInputs V)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
