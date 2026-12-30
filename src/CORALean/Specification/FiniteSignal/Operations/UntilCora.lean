module

public import CORALean.Global.Float.TimeOrder
public import CORALean.Global.StepOf
public import CORALean.Specification.FiniteSignal.FiniteSignal
public import CORALean.Specification.FiniteSignal.Operations.Combine
public import CORALean.Specification.FiniteSignal.Operations.FindIntervals
public import CORALean.Specification.FiniteSignal.Operations.Indicator
public import CORALean.Specification.FiniteSignal.Operations.Mk

@[expose] public section

/-!
# The until of two finite signals in CORA.cpp's order

CORA.cpp's `FiniteSignal::until(I, rhs, low, up)` with time stamps in `𝕋`, Boolean or Kleene: `up`
on each piece `((L & R) - [p, q]) & L` of a run `L` of values at least `up` of the left signal and a
run `R` of the right one, when it has a length, and for `p ≤ 0` also where the right signal is at
least `up` (half-open: at the delay `0` the left signal need not hold, unlike CORA); `low`
elsewhere. The tolerance test `lb - ub <= eps` and the turning of the ends by `min`/`max` are
CORA's; differences round to nearest at `nearest`. `FiniteSignal.untilFloat?` is the sound form
(Boolean, rounded inward, a piece whose ends cross dropped); this one claims nothing at a sound
dtype.

## Inputs
* `V` – the truth values
* `eps` – machine epsilon
* `bot` – the false value of `V`
* `low` – the value without a witness
* `up` – the value with one
* `lsig` – left signal
* `p` – interval lower bound
* `q` – interval upper bound
* `rsig` – right signal

## Output
* the until signal, or none if the durations differ
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   30-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `aux_piece`: the bounds of `((L & R) - [p, q]) & L`, none if an intersection is empty beyond
`eps`; the ends turned by `min`/`max` as CORA.cpp does. -/
@[step_of FiniteSignal.untilCora?]
def FiniteSignal.step_untilPieceCora (eps p : 𝕋) (q : WithTop 𝕋) (L R : Real.Interval 𝕋) :
    Option (𝕋 × 𝕋) :=
  -- 1. L & R
  let lb := if L.inf ≤ R.inf then R.inf else L.inf
  let ub := if L.sup ≤ R.sup then L.sup else R.sup
  if ¬ subUp lb ub ≤ eps then none
  else
    -- 2. (L & R) - [p, q], then & L; `min(lb, ub) - inf` is below every time
    let lo := if lb ≤ ub then lb else ub
    let hi := if lb ≤ ub then ub else lb
    let lb2 := match q with
      | none => L.inf
      | some y => if subDown lo y ≤ L.inf then L.inf else subDown lo y
    let ub2 := if subUp hi p ≤ L.sup then subUp hi p else L.sup
    if ¬ subUp lb2 ub2 ≤ eps then none
    else some (if lb2 ≤ ub2 then (lb2, ub2) else (ub2, lb2))

/-- `indicator(dur, [lo, hi], up)`: `up` on the piece, `bot` elsewhere. -/
@[step_of FiniteSignal.untilCora?]
def FiniteSignal.step_indicatorCora {V : Type} [DecidableEq V] (bot up : V) (dur lo hi : 𝕋) :
    Option (FiniteSignal 𝕋 V) :=
  (FiniteSignal.indicator? dur lo hi (decide (up ≠ bot))).map fun s =>
    ⟨s.time, s.value.map fun b => if b then up else bot⟩


/-- The pieces of the pairs of runs: `low` everywhere, `up` on each piece that has a length. -/
@[step_of FiniteSignal.untilCora?]
def FiniteSignal.step_untilRunsCora {V : Type} [LinearOrder V] (eps : 𝕋) (bot low up : V)
    (lsig : FiniteSignal 𝕋 V) (p : 𝕋) (q : WithTop 𝕋) (rsig : FiniteSignal 𝕋 V) :
    Option (FiniteSignal 𝕋 V) :=
  -- 1. no witness yet: low everywhere
  (FiniteSignal.mk? [lsig.duration] [low]).bind fun sig =>
    -- 2. the runs of values at least up in both signals
    let lint := lsig.findIntervals (fun v => decide (up ≤ v))
    let rint := rsig.findIntervals (fun v => decide (up ≤ v))
    -- 3. up on the piece of every pair of runs that has a length
    (lint.flatMap fun L => rint.map fun R => (L, R)).foldlM (fun sig LR =>
      match FiniteSignal.step_untilPieceCora eps p q LR.1 LR.2 with
      | some (lo, hi) =>
        if lo < hi then
          (FiniteSignal.step_indicatorCora bot up lsig.duration lo hi).bind fun ind =>
            FiniteSignal.combine? (fun x y => max x y) [sig, ind]
        else some sig
      | none => some sig) sig


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA.cpp's `until(I, rhs, low, up)` of finite signals, `I` read by its bounds `p` and `q`. -/
def FiniteSignal.untilCora? {V : Type} [LinearOrder V] (eps : 𝕋) (bot low up : V)
    (lsig : FiniteSignal 𝕋 V) (p : 𝕋) (q : WithTop 𝕋) (rsig : FiniteSignal 𝕋 V) :
    Option (FiniteSignal 𝕋 V) :=
  -- check duration of both signals
  if ¬ TimeOrder.Eqv lsig.duration rsig.duration then none
  else
    (FiniteSignal.step_untilRunsCora eps bot low up lsig p q rsig).bind fun sig =>
      -- 4. with the delay 0 the right-hand side is its own witness
      if ExactLe.le p zero then
        FiniteSignal.combine? (fun x y => if up ≤ y then max x up else x) [sig, rsig]
      else some sig

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
