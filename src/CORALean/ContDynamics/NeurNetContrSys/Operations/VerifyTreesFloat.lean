module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.CheckReachFloat
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachTreesFloat
public import CORALean.ContDynamics.NeurNetContrSys.Operations.VerifySplitFloat
public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval

@[expose] public section

/-!
# Verify of a closed loop

CORA.cpp's verdict `verified` with nothing supplied: the initial set is reached by
`reachTreesFloat` and every specification is checked on the sets of every step
(`checkReachFloat`); where that fails, the box of the initial set is split
(`verifySplitFloat`) and each piece is reached and checked the same way. A reach that fails (the box
of a run leaves the domain of the dynamics, or the sets explode until no error bound holds) verifies
nothing. `false` means unknown; no violation is claimed here.

## Inputs
* `p` – tuning of the elementary functions
* `f` – trees of the plant's components
* `N` – the controller
* `U_ext` – external input set
* `options` – reachability options of a step, its size replaced
* `dt` – control period
* `tFinal` – horizon
* `Δts` – step sizes of a whole period
* `last` – step sizes of the rest of the horizon
* `enlarge` – enlargement of the error
* `fuel` – iteration bound
* `step` – linear step
* `specs` – the specifications
* `cut` – the dimension a box is cut at, and its next state
* `depth` – number of levels of the splits
* `X₀` – the initial set
* `c` – the state of `cut`

## Output
* the verdict and the pieces
-/

-- Authors:       Claude Sonnet 5.6, Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m e : ℕ} {σ : Type}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The verdict of one initial set: its reach completes and its sets pass the check. -/
@[step_of NeurNetContrSys.verifyTreesFloat]
def NeurNetContrSys.step_verdict (p : ℕ) (f : Fin n → DynExpr 𝕋) (N : ControlNet 𝕋 n m)
    (U_ext : Zonotope (Vec 𝕋 e)) (options : LinearSys.ReachFloatOptions 𝕋) (dt tFinal : ℚ)
    (Δts last : List 𝕋) (enlarge : 𝕋) (fuel : ℕ)
    (step : NonlinearSys.LinearStep) (specs : List (NeurNetContrSys.VerifySpec 𝕋 n))
    (X : Zonotope (Vec 𝕋 n)) : Bool :=
  match NeurNetContrSys.reachTreesFloat p f N U_ext options dt tFinal Δts last enlarge fuel step
      X with
  | none => false
  | some Ws => NeurNetContrSys.checkReachFloat specs
      (((Reach.periods dt tFinal Δts last).getD []).map (·.map ToRat.toRat)) X Ws


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The verdict of the initial set and of the splits of its box, each piece reached and checked. -/
def NeurNetContrSys.verifyTreesFloat (p : ℕ) (f : Fin n → DynExpr 𝕋) (N : ControlNet 𝕋 n m)
    (U_ext : Zonotope (Vec 𝕋 e)) (options : LinearSys.ReachFloatOptions 𝕋) (dt tFinal : ℚ)
    (Δts last : List 𝕋) (enlarge : 𝕋) (fuel : ℕ)
    (step : NonlinearSys.LinearStep) (specs : List (NeurNetContrSys.VerifySpec 𝕋 n))
    (cut : σ → Vec 𝕋 n → Vec 𝕋 n → ℕ × σ) (depth : ℕ) (X₀ : Zonotope (Vec 𝕋 n)) (c : σ) :
    NeurNetContrSys.SplitRun 𝕋 n σ :=
  let verdict := NeurNetContrSys.step_verdict p f N U_ext options dt tFinal Δts last enlarge fuel
    step specs
  -- 1. the box of the initial set
  let B := X₀.interval
  -- 2. the initial set, then the pieces of its box
  NeurNetContrSys.verifySplitFloat (verdict X₀)
    (fun lo hi => verdict (⟨lo, hi⟩ : Interval (Vec 𝕋 n)).zonotope) cut depth B.inf B.sup c

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
