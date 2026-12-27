module

public import CORALean.ContDynamics.LinearARX.Operations.SimulateFloat
public import CORALean.ContDynamics.LinearARX.Theorems.LengthGeneralOutputFloat
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.MtimesIntervalMatStored
public import CORALean.ContSet.Zonotope.Float.Operations.Project
public import CORALean.ContSet.Zonotope.Float.Operations.Recenter
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LinearARX.reachFloat`

CORA's `linearARX/reach` in CORA.cpp's order: the run of the centers (`simulateFloat`), and the
deviations of the first outputs and of every input mapped by the general output model
(`generalOutputFloat`), whose dependence over the steps is so kept. The first `p` output sets are
the blocks of the given set. What the input of the centers loses by rounding goes to the deviation.

## Inputs
* `sys` – ARX system
* `Y₀` – set of the first `p` outputs
* `U` – set of the inputs around the given signal
* `u` – given input signal
* `k` – time point

## Output
* set of the output
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps ContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q m p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The input of the centers: the given one plus the center of the inputs' set. -/
@[step_of LinearARX.reachFloat]
def LinearARX.step_centerInput (U : Zonotope (Vec 𝕋 m)) (u : ℕ → Vec 𝕋 m) (j : ℕ) : Vec 𝕋 m :=
  fun i => addDown (u j i) (U.c i)

/-- The inputs minus the input of the centers: the generators, and what its sum was rounded by. -/
@[step_of LinearARX.reachFloat]
def LinearARX.step_inputDeviation (U : Zonotope (Vec 𝕋 m)) (u : ℕ → Vec 𝕋 m) (j : ℕ) :
    Zonotope (Vec 𝕋 m) :=
  let w := LinearARX.step_centerInput U u j
  let D := U.recenter
  { D with I_error := D.I_error.plus ⟨fun _ => zero,
      fun i => maximum zero (subUp (addUp (u j i) (U.c i)) (w i))⟩ }


-- =====================================  MAIN DEFINITION  ====================================== --

def LinearARX.reachFloat (sys : LinearARX 𝕋 q m p) (Y₀ : Zonotope (Vec 𝕋 (p * q)))
    (U : Zonotope (Vec 𝕋 m)) (u : ℕ → Vec 𝕋 m) (k : ℕ) : Zonotope (Vec 𝕋 q) :=
  if h : k < p then Y₀.project fun b => finProdFinEquiv (⟨k, h⟩, b)
  else
    -- 1. the maps of the time point, of the inputs up to it
    let M := (sys.generalOutputFloat (k + 1))[k]'(by
      rw [LinearARX.length_generalOutputFloat]; exact Nat.lt_succ_self k)
    -- 2. the run of the centers, and the first outputs
    let S := Zonotope.pointIn (sys.simulateFloat Y₀.c (LinearARX.step_centerInput U u) k)
      ⊞ Zonotope.mtimesIntervalMatStored M.C Y₀.recenter
    -- 3. the inputs, the first one first
    (List.range (k + 1)).foldl (fun S j => (S ⊞ Zonotope.mtimesIntervalMatStored (M.D j)
      (LinearARX.step_inputDeviation U u j)).materialise) S.materialise

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
