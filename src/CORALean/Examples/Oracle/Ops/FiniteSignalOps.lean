import CORALean.Examples.Oracle.Ops.SignalCodec
import CORALean.Specification.AtomicProposition.Operations.Basic
import CORALean.Specification.FiniteKleeneSignalBuilder.Operations.Basic
import CORALean.Specification.FiniteKleeneSignalBuilder.Operations.KleeneSignal
import CORALean.Specification.FiniteKleeneSignalBuilder.Operations.Mk
import CORALean.Specification.FiniteKleeneSignalBuilder.Operations.SetPossiblyFalse
import CORALean.Specification.FiniteKleeneSignalBuilder.Operations.SetPossiblyTrue
import CORALean.Specification.FiniteSignal.Operations.At
import CORALean.Specification.FiniteSignal.Operations.Combine
import CORALean.Specification.FiniteSignal.Operations.Cutoff
import CORALean.Specification.FiniteSignal.Operations.FindIntervals
import CORALean.Specification.FiniteSignal.Operations.Indicator
import CORALean.Specification.FiniteSignal.Operations.Max
import CORALean.Specification.FiniteSignal.Operations.Set
import CORALean.Specification.FiniteSignal.Operations.UntilCora
import CORALean.Specification.FiniteSignal.Operations.UntilFloat
import CORALean.Specification.Kleene.Operations.Basic
import CORALean.Specification.Instances
import CORALean.Specification.AtomicProposition.Operations.EvaluatePoint
import CORALean.Specification.AtomicProposition.Operations.CanBeTrue
import CORALean.Specification.AtomicProposition.Operations.CanBeFalse
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.ContSet.Interval.Float.Instances

/-!
# The finite-signal ops: CORA's finiteSignal, finiteKleeneSignalBuilder, atomicProposition

`finiteSignal.<name>` runs CORALean's definition of CORA's method on finite signals in
`SignalCodec`'s format, Boolean or, with `"kleene": true`, Kleene; an interval is read by its
bounds, as CORA.cpp does, `inf` as an upper bound past the duration. The builder's ops take and
reply its two Boolean signals `possiblyTrue` and `possiblyFalse`. The fields of each op are listed
in `experiments/oracle/README.md`. Only `until` rounds: at `nearest` it is CORA.cpp's order
(`FiniteSignal.untilCora?`), at a sound dtype `FiniteSignal.untilFloat?` (Boolean only, inner).

## Inputs
* `dops` – dtype operations
* `op` – op name, without the prefix
* `req` – request

## Output
* the op's reply
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps SoundFloatArithmetic
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- What the finite ops need of a value type: the false and true values and the negation. -/
private structure aux_Values (V : Type) where
  bot : V
  top : V
  neg : V → V
  /-- The `xor` of `combine`, Boolean only. -/
  xor? : Option (V → V → V)

/-- The Boolean values. -/
private def aux_boolValues : aux_Values Bool := ⟨false, true, (!·), some (· != ·)⟩

/-- The Kleene values. -/
private def aux_kleeneValues : aux_Values Kleene := ⟨.ff, .tt, Kleene.not, none⟩

/-- A finite signal or CORA.cpp's error. -/
private def aux_some {α : Type} (op what : String) : Option α → Except String α
  | some a => pure a
  | none => throw s!"{op}: {what} (CORA:wrongValue)"

/-- The bounds of a nonempty interval, the upper one `none` for `inf`. -/
private def aux_bounds (op : String) : STLInterval 𝕋 → Except String (𝕋 × WithTop 𝕋)
  | .empty => throw s!"{op}: the interval must not be empty (CORA:wrongValue)"
  | .nonempty l u .. => pure (l, u)

/-- `indicator(dur, I, val)` of CORA.cpp by its bounds: `inf` covers the end of the range. -/
private def aux_indicator {V : Type} [DecidableEq V] (vals : aux_Values V) (dur lo : 𝕋)
    (hi : WithTop 𝕋) (val : V) : Option (FiniteSignal 𝕋 V) :=
  let hi' := hi.getD (if ExactLe.le dur lo then lo else dur)
  if hi.isNone && ExactLe.le dur lo then FiniteSignal.mk? [dur] [vals.bot]
  else (FiniteSignal.indicator? dur lo hi' (decide (val ≠ vals.bot))).map fun s =>
    ⟨s.time, s.value.map fun b => if b then val else vals.bot⟩

/-- The ops of one value type. -/
private def aux_finiteOp {V : Type} [WireTruth V] [DecidableEq V] [LinearOrder V]
    (vals : aux_Values V) (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  let sig? : Except String (FiniteSignal 𝕋 V) := finiteField dops req "sig"
  let reply (s : FiniteSignal 𝕋 V) : Resp := pure [("sig", printFinite dops s)]
  let replyOpt (what : String) (s : Option (FiniteSignal 𝕋 V)) : Resp := do
    reply (← aux_some op what s)
  let fields (fs : List String) := checkFields op req ("kleene" :: fs)
  let time (name : String) : Except String 𝕋 := do dops.readExact name (← scalarField req name)
  match op with
  | "finiteSignal" => some (do fields ["time", "value"]; reply (← parseFinite dops "sig" req))
  | "at" => some (do
    fields ["sig", "t"]
    let v ← aux_some op "the time must lie in [0, duration]" ((← sig?).at? (← time "t"))
    pure [("value", printTruth v)])
  -- the logic at every time, up to the shorter duration
  | "not" => some (do
    fields ["sig"]
    let s ← sig?
    replyOpt "no result" (FiniteSignal.combine? (fun a _ => vals.neg a) [s, s]))
  | "and" | "or" => some (do
    fields ["sig", "other"]
    let f : V → V → V := if op = "and" then min else max
    replyOpt "no result" (FiniteSignal.combine? f [← sig?, ← finiteField dops req "other"]))
  | "combine" => some (do
    fields ["operation", "sig", "other"]
    let f : V → V → V ← match ← strField req "operation", vals.xor? with
      | "and", _ => pure min
      | "or", _ => pure max
      | "not", _ => pure fun a _ => vals.neg a
      | "xor", some x => pure x
      | n, _ => throw s!"combine: `operation` is and, or, not (xor for Boolean signals), not `{n}`"
    replyOpt "no result" (FiniteSignal.combine? f [← sig?, ← finiteField dops req "other"]))
  -- the cut, the runs and the largest value
  | "cutoff" => some (do
    fields ["sig", "dur"]
    replyOpt "the duration must lie in [0, duration]" ((← sig?).cutoff? (← time "dur")))
  | "findIntervals" => some (do
    fields ["sig", "match", "atLeast"]
    let cond : V → Bool ← match fieldOpt req "match", fieldOpt req "atLeast" with
      | some j, none => do let m : V ← parseTruth "match" j; pure (· == m)
      | none, some j => do let m : V ← parseTruth "atLeast" j; pure fun v => decide (m ≤ v)
      | _, _ => throw "findIntervals: needs exactly one of `match` and `atLeast`"
    let Is := (← sig?).findIntervals cond
    pure [("intervals", printStlIntervals dops
      (Is.map fun I => STLInterval.stlIntervalBounds I.inf (some I.sup) true true))])
  | "max" => some (do
    fields ["sig", "I"]
    let s ← sig?
    let (lo, hi) ← aux_bounds op (← stlIntervalField dops req "I")
    letI : Zero V := ⟨vals.bot⟩
    pure [("value", printTruth (FiniteSignal.max s lo (hi.getD s.duration)))])
  -- the signals set on an interval
  | "indicator" => some (do
    fields ["dur", "I", "val"]
    let dur ← time "dur"
    if !(ExactLe.le zero dur) then throw "indicator: the duration must be non-negative \
      (CORA:wrongValue)"
    let (lo, hi) ← aux_bounds op (← stlIntervalField dops req "I")
    replyOpt "the interval must have more than one point"
      (aux_indicator vals dur lo hi (← truthField req "val")))
  | "set" => some (do
    fields ["sig", "I", "value"]
    let s ← sig?
    let (lo, hi) ← aux_bounds op (← stlIntervalField dops req "I")
    replyOpt "the interval must leave more than one time of the signal"
      (s.set? lo (hi.getD s.duration) (← truthField req "value")))
  -- the until, CORA.cpp's at `nearest`, the inner form at a sound dtype
  | "until" => some (do
    fields ["lhs", "I", "rhs", "low", "up", "eps"]
    let lhs : FiniteSignal 𝕋 V ← finiteField dops req "lhs"
    let rhs : FiniteSignal 𝕋 V ← finiteField dops req "rhs"
    let (p, q) ← aux_bounds op (← stlIntervalField dops req "I")
    let low : V ← match fieldOpt req "low" with
      | some j => parseTruth "low" j
      | none => pure vals.bot
    let up : V ← match fieldOpt req "up" with
      | some j => parseTruth "up" j
      | none => pure vals.top
    let eps ← match fieldOpt req "eps" with
      | some _ => time "eps"
      | none => dops.readExact "eps" (.dy ⟨1, -52⟩)
    let what := "the signals must have the same duration"
    if dops.guaranteed then
      match vals.xor? with
      | some _ =>
        if low ≠ vals.bot || up ≠ vals.top then
          throw "until: at a sound dtype only low = false and up = true are served"
        -- the Boolean sound form, on the signals as Boolean ones
        let toB (s : FiniteSignal 𝕋 V) : FiniteSignal 𝕋 Bool := ⟨s.time, s.value.map (· == up)⟩
        let r ← aux_some op what (FiniteSignal.untilFloat? eps (toB lhs) p q (toB rhs))
        reply ⟨r.time, r.value.map fun b => if b then up else low⟩
      | none => throw "until: a Kleene finite until is served at `nearest` only"
    else replyOpt what (FiniteSignal.untilCora? eps vals.bot low up lhs p q rhs))
  | _ => none


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `op` of `finiteSignal.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleFiniteSignalOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match fieldOpt req "kleene" with
  | some (.bool true) => aux_finiteOp aux_kleeneValues dops op req
  | _ => aux_finiteOp aux_boolValues dops op req

/-- `op` of `finiteKleeneSignalBuilder.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleFiniteKleeneSignalBuilderOp (dops : DtypeOps 𝕋) (op : String) (req : Json) :
    Option Resp :=
  let b? : Except String (FiniteKleeneSignalBuilder 𝕋) := do
    pure ⟨← finiteField dops req "possiblyTrue", ← finiteField dops req "possiblyFalse"⟩
  let reply (b : FiniteKleeneSignalBuilder 𝕋) : Resp :=
    pure [("possiblyTrue", printFinite dops b.possiblyTrueSignal),
      ("possiblyFalse", printFinite dops b.possiblyFalseSignal)]
  -- the bounds of `I`, `inf` read as the duration; none for `[lo, inf)` with `lo` past it
  let bounds : Except String (Option (𝕋 × 𝕋)) := do
    let (lo, hi) ← aux_bounds op (← stlIntervalField dops req "I")
    let dur := (← b?).possiblyTrueSignal.duration
    pure (match hi with
      | some h => some (lo, h)
      | none => if ExactLe.le dur lo then none else some (lo, dur))
  let what := "the interval must have more than one point"
  match op with
  | "finiteKleeneSignalBuilder" => some (do
    checkFields op req ["dur"]
    let dur ← dops.readExact "dur" (← scalarField req "dur")
    reply (← aux_some op "the duration must be non-negative" (FiniteKleeneSignalBuilder.mk? dur)))
  | "setPossiblyTrue" | "setPossiblyFalse" => some (do
    checkFields op req ["possiblyTrue", "possiblyFalse", "I"]
    let b ← b?
    -- `I` from past the duration to `inf`: the indicator is false, nothing changes
    match ← bounds with
    | none => reply b
    | some (lo, hi) =>
      reply (← aux_some op what (if op = "setPossiblyTrue" then b.setPossiblyTrue? lo hi
        else b.setPossiblyFalse? lo hi)))
  | "kleeneSignal" => some (do
    checkFields op req ["possiblyTrue", "possiblyFalse"]
    let s ← aux_some op "no result" (← b?).kleeneSignal?
    pure [("sig", printFinite dops s)])
  | _ => none

/-- The containment of boxes, end by end. -/
private instance {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] (k : ℕ) :
    Contains (ℐ𝒱[𝕋] k) (ℐ𝒱[𝕋] k) := containsBoxOuter (S := ℐ𝒱[𝕋])

/-- The test for boxes without a common point. -/
private instance {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] (k : ℕ) :
    IsDisjoint (ℐ𝒱[𝕋] k) (ℐ𝒱[𝕋] k) := isDisjointBoxOuter (S := ℐ𝒱[𝕋])

/-- The proposition of a box `set` read at the 0-based dimensions `dims` of `n`, in `locs`. -/
private def aux_proposition {𝕋 : Type} [FloatOps 𝕋] (dops : DtypeOps 𝕋) (n : Nat) (req : Json) :
    Except String (AtomicProposition ℐ𝒱[𝕋] n) := do
  let dims ← natArrField req "dims"
  let I ← parseIntervalVecFixed dops.readExact dims.size (← field req "set")
  let locs ← natArrField req "locs"
  if h : ∀ k : Fin dims.size, dims[k] < n then
    pure ⟨dims.size, I, fun k => ⟨dims[k], h k⟩, locs.toList⟩
  else throw s!"`dims` must be below {n}, the dimension"

/-- `op` of `atomicProposition.`, run; `none` for a name this file does not serve. -/
def handleAtomicPropositionOp {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]
    (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "containsLoc" => some (do
    checkFields op req ["locs", "loc"]
    let locs ← natArrField req "locs"
    let loc ← natField req "loc"
    let ap : AtomicProposition (fun _ => Unit) 0 := ⟨0, (), Fin.elim0, locs.toList⟩
    valueBool (ap.containsLoc loc))
  -- a point, and a box of points: `true` only where some point satisfies or violates it
  | "evaluatePoint" => some (do
    checkFields op req ["set", "dims", "locs", "loc", "x"]
    let ⟨n, x⟩ ← parseVecDyn dops.readExact (← field req "x")
    let ap ← aux_proposition dops n req
    valueBool (ap.evaluatePoint x (← natField req "loc")))
  -- the stored proposition of the raw fields, and its value at a point
  | "build" => some (do
    checkFields op req ["set", "dims", "locs", "loc", "x"]
    let ⟨n, x⟩ ← parseVecDyn dops.readExact (← field req "x")
    let ap ← aux_proposition dops n req
    pure [("set", printIntervalVec dops.showExact ap.set),
      ("dims", Lean.toJson (Array.ofFn fun k => (ap.dims k).val)),
      ("locs", Lean.toJson ap.locs.toArray),
      ("value", Json.bool (ap.evaluatePoint x (← natField req "loc")))])
  | "canBeTrue" | "canBeFalse" => some (do
    checkFields op req ["set", "dims", "locs", "loc", "S"]
    let n ← natField (← field (← field req "S") "inf") "rows"
    let S ← parseIntervalVecFixed dops.readExact n (← field req "S")
    let ap ← aux_proposition dops n req
    let loc ← natField req "loc"
    valueBool (if op == "canBeTrue" then ap.canBeTrue (𝕋 := 𝕋) S loc
      else ap.canBeFalse (𝕋 := 𝕋) S loc))
  | _ => none

/-- Every op of `finiteSignal.`, without the prefix. -/
def finiteSignalOpNames : List String :=
  [ "finiteSignal", "at", "not", "and", "or", "combine", "cutoff", "findIntervals", "max",
    "indicator", "set", "until" ]

/-- Every op of `finiteKleeneSignalBuilder.`, without the prefix. -/
def finiteKleeneSignalBuilderOpNames : List String :=
  [ "finiteKleeneSignalBuilder", "setPossiblyTrue", "setPossiblyFalse", "kleeneSignal" ]

/-- Every op of `atomicProposition.`, without the prefix. -/
def atomicPropositionOpNames : List String :=
  [ "build", "containsLoc", "evaluatePoint", "canBeTrue", "canBeFalse" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
