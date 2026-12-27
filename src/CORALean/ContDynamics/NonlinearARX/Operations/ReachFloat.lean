module

public import CORALean.ContDynamics.NonlinearARX.Operations.StateSpaceTrees
public import CORALean.ContDynamics.NonlinearSys.Operations.DynModelThirdFloat
public import CORALean.ContDynamics.NonlinearSysDT.Operations.ReachFloat
public import CORALean.ContSet.Zonotope.Float.Operations.CartProd
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.ContSet.Zonotope.Float.Operations.Point
public import CORALean.ContSet.Zonotope.Float.Operations.Project
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The reachable output sets of a nonlinear ARX model, in floats

CORA's `nonlinearARX/reach` in CORA.cpp's order: the steps of `NonlinearSysDT.reachFloat` for the
state-space form with the past inputs as states, from the product of the given outputs and of the
sets of the first `p` inputs. The first `p` output sets are the blocks of the given ones, the others
the last output block of each step.

## Inputs
* `m` – number of inputs
* `ps` – the order of the elementary functions' series
* `κ` – tensor order
* `oe` – order the deviations are reduced to for the quadratic map
* `ρ` – order of the reachable sets
* `f` – the trees of the next output over the window and the inputs `u(k-p), …, u(k)`
* `Y₀` – the window of the first `p` outputs, the oldest first
* `U` – the inputs at each time point
* `K` – number of time points

## Output
* the output set of each time point, none if a step fails
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {q p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The product of the input sets of the time points `0, …, j - 1`. -/
@[step_of NonlinearARX.reachFloat]
def NonlinearARX.step_inputWindow {m : ℕ} (U : ℕ → Zonotope (Vec 𝕋 m)) :
    (j : ℕ) → Zonotope (Vec 𝕋 (j * m))
  | 0 => Zonotope.point fun _ => FloatOps.zero
  | j + 1 => ((NonlinearARX.step_inputWindow U j).cartProd (U j)).project
      (Fin.cast (Nat.succ_mul j m))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The output sets of the time points `0, …, K - 1`. -/
def NonlinearARX.reachFloat {m : ℕ} (ps κ oe ρ : ℕ) (f : Fin q → DynExpr 𝕋)
    (Y₀ : Zonotope (Vec 𝕋 (p * q))) (U : ℕ → Zonotope (Vec 𝕋 m)) (K : ℕ) :
    Option (List (Zonotope (Vec 𝕋 q))) :=
  if hp : 0 < p then
    -- 1. the state-space form and its initial set
    let fm := NonlinearSys.dynModelThirdFloat ps (p * q + p * m) m
      (NonlinearARX.stateSpaceTrees (p := p) m f)
    let R₀ := (Y₀.cartProd (NonlinearARX.step_inputWindow U p)).materialise
    -- 2. the steps, the input set of step `i` that of the time point `p + i`
    (NonlinearSysDT.reachFloat fm κ oe ρ (fun i => U (p + i)) (K - p) 0 R₀).map fun L =>
      -- 3. the given outputs, then the newest output of each step
      (List.ofFn fun a : Fin p => Y₀.project fun b : Fin q => finProdFinEquiv (a, b))
        ++ L.map fun S => S.1.project fun b : Fin q =>
          Fin.castAdd (p * m) (finProdFinEquiv (⟨p - 1, Nat.sub_lt hp one_pos⟩, b))
  else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
