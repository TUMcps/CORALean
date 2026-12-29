module

public import CORALean.Global.Float.Interfaces
public import CORALean.Global.Float.RatUp
public import CORALean.Specification.STL.Definitions.Tree
public import CORALean.Specification.STL.Operations.Basic
public import CORALean.Specification.STL.Operations.TreeTemporal

@[expose] public section

/-!
# The windows on multiples of a time step, at float

CORA.cpp's `priv_scale_time(phi, dt, unit)`, behind `consistentTimeStep` (`unit = dt`) and
`sampledTime` (`unit = 1`): every bound is counted in steps, `(1 / dt) * t` rounded to nearest. A
window of whole steps up to `tol` keeps them, rounded; otherwise until and finally shrink to the
multiples inside (false if none is left), release and globally grow to those outside. A next between
two multiples becomes a globally over both. A formula with a negated temporal operator is put into
negation normal form first: below a negation a shrunk window would weaken the formula (CORA shrinks
it there). The bounds times `unit` are rounded to nearest; the roundings to steps are exact.

## Inputs
* `tol` – the tolerance of a whole number of steps
* `dt` – time step
* `unit` – the time of one step in the result
* `φ` – formula

## Output
* the formula with its windows on multiples of the step
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether a negation stands over a temporal operator. -/
@[step_of STL.Tree.scaleTimeFloat]
def STL.Tree.step_negatesTemporal : STL.Tree 𝕋 𝕋 n → Bool
  | .not φ => φ.temporal || φ.step_negatesTemporal
  | .and φ ψ | .or φ ψ => φ.step_negatesTemporal || ψ.step_negatesTemporal
  | .until _ _ φ ψ | .release _ _ φ ψ => φ.step_negatesTemporal || ψ.step_negatesTemporal
  | .finally _ _ φ | .globally _ _ φ | .next _ φ => φ.step_negatesTemporal
  | _ => false

/-- The integer `k` as a float. -/
@[step_of STL.Tree.scaleTimeFloat]
def STL.step_stepInt (k : ℤ) : 𝕋 := if 0 ≤ k then ratUp (k : ℚ) else neg (ratUp ((-k : ℤ) : ℚ))

/-- C++'s `std::round`, half away from zero. -/
@[step_of STL.Tree.scaleTimeFloat]
def STL.step_stepRound (v : 𝕋) : ℤ :=
  let q := ToRat.toRat v
  if 0 ≤ q then ⌊q + 1 / 2⌋ else -⌊-q + 1 / 2⌋

/-- A bound counted in steps. -/
@[step_of STL.Tree.scaleTimeFloat]
def STL.step_stepCount (dt t : 𝕋) : 𝕋 := mulUp (divUp one dt) t

/-- Whether a count is a whole number of steps, up to `tol`. -/
@[step_of STL.Tree.scaleTimeFloat]
def STL.step_stepWhole (tol v : 𝕋) : Bool :=
  |(STL.step_stepRound v : ℚ) - ToRat.toRat v| ≤ ToRat.toRat tol

/-- `k` steps as a time. -/
@[step_of STL.Tree.scaleTimeFloat]
def STL.step_stepTime (unit : 𝕋) (k : ℤ) : 𝕋 := mulUp (STL.step_stepInt k) unit

/-- The window: rounded on multiples, else shrunk to the multiples inside (`inward`) or grown. -/
@[step_of STL.Tree.scaleTimeFloat]
def STL.step_stepWindow (tol dt unit a b : 𝕋) (inward : Bool) : 𝕋 × 𝕋 :=
  let f := STL.step_stepCount dt a
  let t := STL.step_stepCount dt b
  if STL.step_stepWhole tol f && STL.step_stepWhole tol t then
    (STL.step_stepTime unit (STL.step_stepRound f), STL.step_stepTime unit (STL.step_stepRound t))
  else if inward then
    (STL.step_stepTime unit ⌈ToRat.toRat f⌉, STL.step_stepTime unit ⌊ToRat.toRat t⌋)
  else (STL.step_stepTime unit ⌊ToRat.toRat f⌋, STL.step_stepTime unit ⌈ToRat.toRat t⌉)

/-- The windows of the formula moved, node by node. -/
@[step_of STL.Tree.scaleTimeFloat]
def STL.Tree.step_scaleWindows (tol dt unit : 𝕋) : STL.Tree 𝕋 𝕋 n → STL.Tree 𝕋 𝕋 n
  | .not φ => .not (φ.step_scaleWindows tol dt unit)
  | .and φ ψ => .and (φ.step_scaleWindows tol dt unit) (ψ.step_scaleWindows tol dt unit)
  | .or φ ψ => .or (φ.step_scaleWindows tol dt unit) (ψ.step_scaleWindows tol dt unit)
  -- a next on a multiple stays a next; between two it becomes a globally over both
  | .next a φ =>
    let f := STL.step_stepCount dt a
    if STL.step_stepWhole tol f then
      .next (STL.step_stepTime unit (STL.step_stepRound f)) (φ.step_scaleWindows tol dt unit)
    else .globally (STL.step_stepTime unit ⌊ToRat.toRat f⌋)
      (STL.step_stepTime unit ⌈ToRat.toRat f⌉) (φ.step_scaleWindows tol dt unit)
  -- until and finally shrink, false without a multiple inside; release and globally grow
  | .until a b φ ψ =>
    let w := STL.step_stepWindow tol dt unit a b true
    if ExactLe.le w.1 w.2 then
      .until w.1 w.2 (φ.step_scaleWindows tol dt unit) (ψ.step_scaleWindows tol dt unit)
    else .ff
  | .finally a b φ =>
    let w := STL.step_stepWindow tol dt unit a b true
    if ExactLe.le w.1 w.2 then .finally w.1 w.2 (φ.step_scaleWindows tol dt unit) else .ff
  | .release a b φ ψ =>
    let w := STL.step_stepWindow tol dt unit a b false
    .release w.1 w.2 (φ.step_scaleWindows tol dt unit) (ψ.step_scaleWindows tol dt unit)
  | .globally a b φ =>
    let w := STL.step_stepWindow tol dt unit a b false
    .globally w.1 w.2 (φ.step_scaleWindows tol dt unit)
  | φ => φ


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `priv_scale_time(phi, dt, unit)` of CORA.cpp. -/
def STL.Tree.scaleTimeFloat (tol dt unit : 𝕋) (φ : STL.Tree 𝕋 𝕋 n) : STL.Tree 𝕋 𝕋 n :=
  -- under a negation a shrunk window would weaken the formula: then negation normal form first
  STL.Tree.step_scaleWindows tol dt unit
    (if φ.step_negatesTemporal then φ.negationNormalForm else φ)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
