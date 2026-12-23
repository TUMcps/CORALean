module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.CheckReachFloat
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachPolyTreesFloat
public import CORALean.ContDynamics.NeurNetContrSys.Operations.VerifySplitFloat
public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope
public import CORALean.ContSet.Conversion.Float.Operations.PolyZonotope_to_Interval
public import CORALean.ContSet.Conversion.Float.Operations.PolyZonotope_to_Zonotope
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_PolyZonotope

@[expose] public section

/-!
# Verify of a closed loop from a polynomial zonotope

CORA.cpp's verdict `verified` with nothing supplied: the initial set is reached by
`reachPolyTreesFloat` and every specification is checked on the sets of every step
(`checkReachFloat`); where that fails, the box of the initial set is split
(`verifySplitFloat`) and each piece is reached and checked the same way. A reach that fails (the box
of a run leaves the domain of the dynamics, or the sets explode until no error bound holds) verifies
nothing. `false` means unknown; no violation is claimed here.

## Inputs
* `p` – tuning of the elementary functions
* `f` – trees of the plant's components
* `N` – the controller
* `U_ext` – external input set
* `dt` – control period
* `tFinal` – horizon
* `Δts` – step sizes of a whole period
* `last` – step sizes of the rest of the horizon
* `η` – Taylor order
* `ρ` – zonotope order
* `enlarge` – enlargement of the error
* `fuel` – iteration bound
* `order` – column order of the polynomial zonotopes
* `tensor3` – orders of the third-order error, if used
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
@[step_of NeurNetContrSys.verifyPolyTreesFloat]
def NeurNetContrSys.step_verdictPoly (p : ℕ) (f : Fin n → DynExpr 𝕋) (N : ControlNet 𝕋 n m)
    (U_ext : Zonotope (Vec 𝕋 e)) (dt tFinal : ℚ) (Δts last : List 𝕋) (η ρ : ℕ) (enlarge : 𝕋)
    (fuel : ℕ) (order : ℕ → Array (Array ℕ) → Array ℕ) (tensor3 : Option (ℕ × ℕ))
    (specs : List (NeurNetContrSys.VerifySpec 𝕋 n)) (X : PolyZonotope (Vec 𝕋 n)) : Bool :=
  match NeurNetContrSys.reachPolyTreesFloat p f N U_ext dt tFinal Δts last η ρ enlarge fuel order
      tensor3 X with
  | none => false
  | some Ws => NeurNetContrSys.checkReachFloat specs
      (((Reach.periods dt tFinal Δts last).getD []).map (·.map ToRat.toRat)) X.zonotope
      (Ws.map fun W => W.map fun S => (S.1.zonotope, S.2.zonotope))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The verdict of the initial set and of the splits of its box, each piece reached and checked. -/
def NeurNetContrSys.verifyPolyTreesFloat (p : ℕ) (f : Fin n → DynExpr 𝕋) (N : ControlNet 𝕋 n m)
    (U_ext : Zonotope (Vec 𝕋 e)) (dt tFinal : ℚ) (Δts last : List 𝕋) (η ρ : ℕ) (enlarge : 𝕋)
    (fuel : ℕ) (order : ℕ → Array (Array ℕ) → Array ℕ) (tensor3 : Option (ℕ × ℕ))
    (specs : List (NeurNetContrSys.VerifySpec 𝕋 n))
    (cut : σ → Vec 𝕋 n → Vec 𝕋 n → ℕ × σ) (depth : ℕ) (X₀ : PolyZonotope (Vec 𝕋 n)) (c : σ) :
    NeurNetContrSys.SplitRun 𝕋 n σ :=
  let verdict := NeurNetContrSys.step_verdictPoly p f N U_ext dt tFinal Δts last η ρ enlarge fuel
    order tensor3 specs
  -- 1. the box of the initial set
  let B := X₀.interval
  -- 2. the initial set, then the pieces of its box
  NeurNetContrSys.verifySplitFloat (verdict X₀)
    (fun lo hi => verdict (⟨lo, hi⟩ : Interval (Vec 𝕋 n)).zonotope.polyZonotope) cut depth
    B.inf B.sup c

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
