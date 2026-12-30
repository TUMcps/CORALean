import CORALean.Examples.Oracle.Ops.SignalCodec
import CORALean.Specification.FourValued.Operations.And
import CORALean.Specification.FourValued.Operations.Not
import CORALean.Specification.FourValued.Operations.Or
import CORALean.Specification.FourValuedSignal.Operations.And
import CORALean.Specification.FourValuedSignal.Operations.Basic
import CORALean.Specification.FourValuedSignal.Operations.Combine
import CORALean.Specification.FourValuedSignal.Operations.ConclusiveInterval
import CORALean.Specification.FourValuedSignal.Operations.FindIntervals
import CORALean.Specification.FourValuedSignal.Operations.Merge
import CORALean.Specification.FourValuedSignal.Operations.Or
import CORALean.Specification.FourValuedSignal.Operations.ToKleeneSignal
import CORALean.Specification.FourValuedSignal.Operations.UntilCora
import CORALean.Specification.FourValuedSignal.Operations.UntilExact
import CORALean.Specification.FourValuedSignal.Operations.UntilFloat
import CORALean.Specification.Kleene.Operations.And
import CORALean.Specification.Kleene.Operations.Or
import CORALean.Specification.KleeneSignal.Operations.And
import CORALean.Specification.KleeneSignal.Operations.Basic
import CORALean.Specification.KleeneSignal.Operations.Combine
import CORALean.Specification.KleeneSignal.Operations.FindIntervals
import CORALean.Specification.KleeneSignal.Operations.Or
import CORALean.Specification.KleeneSignal.Operations.ToBoolSignal
import CORALean.Specification.KleeneSignal.Operations.UntilCora
import CORALean.Specification.KleeneSignal.Operations.UntilExact
import CORALean.Specification.KleeneSignal.Operations.UntilFloat
import CORALean.Specification.OnlineReachSetAnalyzer.Operations.EvaluateExact
import CORALean.Specification.PointSegmentSignal.Operations.AllTrue
import CORALean.Specification.PointSegmentSignal.Operations.AnyTrue
import CORALean.Specification.PointSegmentSignal.Operations.Basic
import CORALean.Specification.PointSegmentSignal.Operations.Combine
import CORALean.Specification.PointSegmentSignal.Operations.CutAtFirstFallingEdge
import CORALean.Specification.PointSegmentSignal.Operations.FindIntervals
import CORALean.Specification.PointSegmentSignal.Operations.FindLast
import CORALean.Specification.PointSegmentSignal.Operations.Indicator
import CORALean.Specification.PointSegmentSignal.Operations.Set
import CORALean.Specification.PointSegmentSignal.Operations.UntilExact
import CORALean.Specification.PointSegmentSignal.Operations.UntilFloat
import CORALean.Specification.TentativeKleeneSignal.Operations.At
import CORALean.Specification.TentativeKleeneSignal.Operations.Basic
import CORALean.Specification.TentativeKleeneSignal.Operations.GetInterval
import CORALean.Specification.TentativeKleeneSignal.Operations.Observe
import CORALean.Specification.TentativeKleeneSignal.Operations.ToFourValued

/-!
# The signal ops: CORA's pointSegmentSignal, kleeneSignal, fourValuedSignal, tentativeKleeneSignal

`<class>.<name>` runs CORALean's definition of CORA's method on signals in `SignalCodec`'s format
and intervals in `StlCodec`'s; the fields of each op are listed in `experiments/oracle/README.md`.
Only `until` rounds: at `nearest` it is CORA.cpp's order (`untilFloat` with `minus`,
`KleeneSignal.untilCora`, `FourValuedSignal.untilCora`), at a sound dtype the sound form
(`untilFloat` with `minusInward`, inner; `KleeneSignal.untilFloat`, `FourValuedSignal.untilFloat`).
`untilExact` rounds nothing (`untilExact_exact`): its times are exact, at every dtype the same.
The other ops compare times exactly and copy them, so every dtype answers the same.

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

/-- The Boolean operation of `combine` by name. -/
private def aux_boolFn (name : String) : Except String (List Bool → Bool) :=
  match name with
  | "and" => pure fun bs => bs.all id
  | "or" => pure fun bs => bs.any id
  | "xor" => pure fun bs => bs.foldl (fun a b => a != b) false
  | "not" => pure fun bs => !(bs.headD false)
  | n => throw s!"combine: `operation` is and, or, xor or not, not `{n}`"

/-- The Kleene operation of `combine` by name. -/
private def aux_kleeneFn (name : String) : Except String (List Kleene → Kleene) :=
  match name with
  | "and" => pure fun vs => vs.foldl Kleene.and .tt
  | "or" => pure fun vs => vs.foldl Kleene.or .ff
  | "not" => pure fun vs => Kleene.not (vs.headD .ff)
  | n => throw s!"combine: `operation` is and, or or not, not `{n}`"

/-- The four-valued operation of `combine` by name. -/
private def aux_fourValuedFn (name : String) : Except String (List FourValued → FourValued) :=
  match name with
  | "and" => pure fun vs => vs.foldl FourValued.and .tt
  | "or" => pure fun vs => vs.foldl FourValued.or .ff
  | "not" => pure fun vs => FourValued.not (vs.headD .ff)
  | n => throw s!"combine: `operation` is and, or or not, not `{n}`"

/-- The signal list `sigs` of the request, at least one (CORA.cpp's check). -/
private def aux_sigs {V : Type} [WireTruth V] [DecidableEq V] (dops : DtypeOps 𝕋) (op : String)
    (req : Json) : Except String (Array (FlatSignal 𝕋 V)) := do
  let a ← arrField req "sigs"
  if a.isEmpty then throw s!"{op}: there must be a signal (CORA:wrongValue)"
  a.mapM (parseFlat dops "sigs")

/-- `PointSegmentSignal.combine` of `f` over the signals, one output. -/
private def aux_combineBool (f : List Bool → Bool) (sigs : Array (PointSegmentSignal 𝕋)) :
    PointSegmentSignal 𝕋 :=
  PointSegmentSignal.combine (ι := Fin sigs.size) (κ := Unit) (fun args _ => f (List.ofFn args))
    (fun i => sigs[i]) ()

/-- The interval field `name`, `[0, inf)` when it is absent (CORA.cpp's default). -/
private def aux_intervalOr (dops : DtypeOps 𝕋) (req : Json) (name : String) :
    Except String (STLInterval 𝕋) :=
  match fieldOpt req name with
  | some j => parseStlInterval dops j
  | none => pure (STLInterval.stlIntervalBounds zero ⊤ true false)

/-- The optional truth value field `name`. -/
private def aux_truthOpt {V : Type} [WireTruth V] (req : Json) (name : String) :
    Except String (Option V) :=
  match fieldOpt req name with
  | some j => some <$> parseTruth name j
  | none => pure none

/-- The truth value field `name`, `dflt` when it is absent. -/
private def aux_truthOr {V : Type} [WireTruth V] (req : Json) (name : String) (dflt : V) :
    Except String V := do
  pure ((← aux_truthOpt req name).getD dflt)

/-- The reply `value` of a truth value. -/
private def aux_value {V : Type} [WireTruth V] (v : V) : Resp := pure [("value", printTruth v)]

/-- An exact time: `m*2^e` where the denominator is a power of two, as at every binary dtype, else
`m*10^-d`, as at a decimal one. -/
private def aux_showExactRat (x : ExactRat) : String :=
  let q := x.val
  if q.den = 2 ^ q.den.log2 then showExactDyadic ⟨q.num, -(q.den.log2 : Int)⟩ else
    let d := ((List.range (q.den.log2 + 1)).find? fun d => 10 ^ d % q.den = 0).getD 0
    s!"{q.num * (10 ^ d / q.den : ℕ)}*10^-{d}"

/-- A signal with exact times, in the format of `printFlat`. -/
private def aux_printExact {V : Type} [WireTruth V] (s : FlatSignal ExactRat V) : Json :=
  Json.mkObj [("timePoints", Json.arr (s.times.toArray.map (Json.str ∘ aux_showExactRat))),
    ("values", Json.arr (s.values.toArray.map printTruth))]

/-- A desugared formula of the request: `{"op": ..., "args": [...]}`, a proposition
`{"op": "ap", "name": ...}` with its finite signal in `signals`, an until with its window `I`. -/
private partial def aux_parseFormula (dops : DtypeOps 𝕋) (signals : Json) (j : Json) :
    Except String (OnlineReachSetAnalyzer.Formula 𝕋 (FiniteSignal 𝕋 Kleene)) := do
  let op ← strField j "op"
  let args : List Json := (((fieldOpt j "args").bind (·.getArr?.toOption)).getD #[]).toList
  let sub := aux_parseFormula dops signals
  match op, args with
  | "true", [] => pure .tt
  | "false", [] => pure .ff
  | "ap", [] =>
    let k ← strField j "name"
    pure (.ap k (← finiteField dops signals k))
  | "not", [a] => pure (.not (← sub a))
  | "and", [a, b] => pure (.and (← sub a) (← sub b))
  | "or", [a, b] => pure (.or (← sub a) (← sub b))
  | "until", [a, b] => pure (.until (← parseStlInterval dops (← field j "I")) (← sub a) (← sub b))
  | _, _ => throw s!"unknown formula `{op}` or wrong number of arguments (desugar it first)"


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `op` of `pointSegmentSignal.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handlePointSegmentSignalOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  let sig? : Except String (PointSegmentSignal 𝕋) := do
    pure (FlatSignal.toBool (← flatField dops req "sig"))
  let reply (s : PointSegmentSignal 𝕋) : Resp := pure [("sig", printFlat dops (flatOfBool s))]
  match op with
  -- the constructors
  | "pointSegmentSignal" => some (do
    checkFields op req ["timePoints", "values"]
    reply (FlatSignal.toBool (← parseFlat dops "sig" req)))
  | "indicator" => some (do
    checkFields op req ["I", "val", "default"]
    reply (PointSegmentSignal.indicator (← stlIntervalField dops req "I")
      (← truthField req "val") (← truthField req "default")))
  | "uniformSignal" => some (do
    checkFields op req ["val"]
    let v : Bool ← truthField req "val"
    reply (PointSegmentSignal.indicator STLInterval.empty v v))
  -- the value at a time, and the signal set on an interval
  | "at" => some (do
    checkFields op req ["sig", "t"]
    aux_value ((← sig?).at (← timeField dops req "t")))
  | "set" => some (do
    checkFields op req ["sig", "I", "value"]
    reply ((← sig?).set (← stlIntervalField dops req "I") (← truthField req "value")))
  -- the logic at every time
  | "not" => some (do checkFields op req ["sig"]; reply (← sig?).not)
  | "and" | "or" => some (do
    checkFields op req ["sigs"]
    let sigs := (← (aux_sigs dops op req : Except String (Array (FlatSignal 𝕋 Bool)))).map
      FlatSignal.toBool
    reply (aux_combineBool (if op = "and" then (·.all id) else (·.any id)) sigs))
  | "combine" => some (do
    checkFields op req ["operation", "sigs"]
    let f ← aux_boolFn (← strField req "operation")
    let sigs := (← (aux_sigs dops op req : Except String (Array (FlatSignal 𝕋 Bool)))).map
      FlatSignal.toBool
    reply (aux_combineBool f sigs))
  -- the runs and the queries of a value
  | "findIntervals" => some (do
    checkFields op req ["sig", "match"]
    let m ← aux_truthOr req "match" true
    pure [("intervals", printStlIntervals dops ((← sig?).findIntervals (· == m)))])
  | "findLast" => some (do
    checkFields op req ["sig", "match"]
    let e := (← sig?).findLast (← aux_truthOr req "match" true)
    pure [("time", printUpperBound dops e.1), ("closed", Json.bool e.2)])
  | "allTrue" | "anyTrue" => some (do
    checkFields op req ["sig", "I", "match"]
    let s ← sig?
    let I ← aux_intervalOr dops req "I"
    let m ← aux_truthOr req "match" true
    let args := (I.lowerBound, I.upperBound, I.lowerClosed, I.upperClosed)
    valueBool (if op = "allTrue" then s.allTrue args.1 args.2.1 args.2.2.1 args.2.2.2 (· == m)
      else s.anyTrue args.1 args.2.1 args.2.2.1 args.2.2.2 (· == m)))
  | "cutAtFirstFallingEdge" => some (do
    checkFields op req ["sig"]; reply (← sig?).cutAtFirstFallingEdge)
  -- equality, value by value
  | "isequal" => some (do
    checkFields op req ["sig", "other", "tol"]
    checkTol op req
    valueBool ((← sig?).eq (FlatSignal.toBool (← flatField dops req "other"))))
  -- the until, CORA.cpp's at `nearest`, the inner form at a sound dtype
  | "until" => some (do
    checkFields op req ["lhs", "I", "rhs"]
    let lhs := FlatSignal.toBool (← flatField dops req "lhs")
    let rhs := FlatSignal.toBool (← flatField dops req "rhs")
    let I ← stlIntervalField dops req "I"
    reply (if dops.guaranteed then lhs.untilFloat STLInterval.minusInward I rhs
      else lhs.untilFloat STLInterval.minus I rhs))
  -- the until without rounding: exact time stamps
  | "untilExact" => some (do
    checkFields op req ["lhs", "I", "rhs"]
    let lhs := FlatSignal.toBool (← flatField dops req "lhs")
    let rhs := FlatSignal.toBool (← flatField dops req "rhs")
    let r := lhs.untilExact (← stlIntervalField dops req "I") rhs
    pure [("sig", aux_printExact (flatOfBool r))])
  | _ => none

/-- `op` of `kleeneSignal.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleKleeneSignalOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  let sig? : Except String (KleeneSignal 𝕋) := do
    pure (FlatSignal.toKleene (← flatField dops req "sig"))
  let reply (s : KleeneSignal 𝕋) : Resp := pure [("sig", printFlat dops (flatOfKleene s))]
  let sigs? : Except String (Array (KleeneSignal 𝕋)) := do
    pure ((← (aux_sigs dops op req : Except String (Array (FlatSignal 𝕋 Kleene)))).map
      FlatSignal.toKleene)
  match op with
  -- the constructors and the conversion of a Boolean signal
  | "kleeneSignal" => some (do
    checkFields op req ["timePoints", "values"]
    reply (FlatSignal.toKleene (← parseFlat dops "sig" req)))
  | "indicator" => some (do
    checkFields op req ["I", "val", "default"]
    reply (KleeneSignal.indicator (← stlIntervalField dops req "I") (← truthField req "val")
      (← truthField req "default")))
  | "uniformSignal" => some (do
    checkFields op req ["val"]
    let v : Kleene ← truthField req "val"
    reply (KleeneSignal.indicator STLInterval.empty v v))
  | "fromBoolSignal" => some (do
    checkFields op req ["sig"]
    reply (KleeneSignal.fromBoolSignal (FlatSignal.toBool (← flatField dops req "sig"))))
  -- the conversion to a Boolean signal, CORA's error where a value is unknown and not mapped
  | "toBoolSignal" => some (do
    checkFields op req ["sig", "mapUnknownTo"]
    let s ← sig?
    let b ← match ← aux_truthOpt req "mapUnknownTo" with
      | some m => pure (s.toBoolSignal m)
      | none => match s.toBoolSignal? with
        | some b => pure b
        | none => throw "toBoolSignal: the signal is unknown at some time: give mapUnknownTo \
            (CORA:notDefined)"
    pure [("sig", printFlat dops (flatOfBool b))])
  -- the value at a time, and the signal set on an interval
  | "at" => some (do
    checkFields op req ["sig", "t"]
    aux_value ((← sig?).at (← timeField dops req "t")))
  | "set" => some (do
    checkFields op req ["sig", "I", "value"]
    reply ((← sig?).set (← stlIntervalField dops req "I") (← truthField req "value")))
  -- the logic at every time
  | "not" => some (do checkFields op req ["sig"]; reply (← sig?).not)
  | "and" => some (do
    checkFields op req ["sigs"]
    let sigs ← sigs?
    reply (KleeneSignal.and_ (ι := Fin sigs.size) fun i => sigs[i]))
  | "or" => some (do
    checkFields op req ["sigs"]
    let sigs ← sigs?
    reply (KleeneSignal.or_ (ι := Fin sigs.size) fun i => sigs[i]))
  | "combine" => some (do
    checkFields op req ["operation", "sigs"]
    let f ← aux_kleeneFn (← strField req "operation")
    let sigs ← sigs?
    reply (KleeneSignal.combine (ι := Fin sigs.size) (κ := Unit) (fun args _ => f (List.ofFn args))
      (fun i => sigs[i]) ()))
  -- the runs of a value, and equality
  | "findIntervals" => some (do
    checkFields op req ["sig", "match"]
    pure [("intervals", printStlIntervals dops
      ((← sig?).findIntervals (← aux_truthOr req "match" Kleene.tt)))])
  | "isequal" => some (do
    checkFields op req ["sig", "other", "tol"]
    checkTol op req
    valueBool ((← sig?).eq (FlatSignal.toKleene (← flatField dops req "other"))))
  -- the until, CORA.cpp's at `nearest`, the sound form at a sound dtype
  | "until" => some (do
    checkFields op req ["lhs", "I", "rhs"]
    let lhs := FlatSignal.toKleene (← flatField dops req "lhs")
    let rhs := FlatSignal.toKleene (← flatField dops req "rhs")
    let I ← stlIntervalField dops req "I"
    reply (if dops.guaranteed then lhs.untilFloat I rhs else lhs.untilCora I rhs))
  -- the until without rounding: exact time stamps
  | "untilExact" => some (do
    checkFields op req ["lhs", "I", "rhs"]
    let lhs := FlatSignal.toKleene (← flatField dops req "lhs")
    let rhs := FlatSignal.toKleene (← flatField dops req "rhs")
    let r := lhs.untilExact (← stlIntervalField dops req "I") rhs
    pure [("sig", aux_printExact (flatOfKleene r))])
  -- a whole formula on the finite signals of its propositions, without rounding
  | "evaluate" => some (do
    checkFields op req ["phi", "signals"]
    let φ ← aux_parseFormula dops (← field req "signals") (← field req "phi")
    pure [("sig", aux_printExact (flatOfKleene φ.evaluateExact))])
  | _ => none

/-- `op` of `fourValuedSignal.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleFourValuedSignalOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  let sig? : Except String (FourValuedSignal 𝕋) := do
    pure (FlatSignal.toFourValued (← flatField dops req "sig"))
  let reply (s : FourValuedSignal 𝕋) : Resp := pure [("sig", printFlat dops (flatOfFourValued s))]
  let replyOpt (s : Option (FourValuedSignal 𝕋)) : Resp := match s with
    | some s => reply s
    | none => throw s!"{op}: the inconclusive part is not Boolean (CORA:notDefined)"
  let sigs? : Except String (Array (FourValuedSignal 𝕋)) := do
    pure ((← (aux_sigs dops op req : Except String (Array (FlatSignal 𝕋 FourValued)))).map
      FlatSignal.toFourValued)
  match op with
  -- the constructors and the conversion of a Kleene signal
  | "fourValuedSignal" => some (do
    checkFields op req ["timePoints", "values"]
    reply (FlatSignal.toFourValued (← parseFlat dops "sig" req)))
  | "indicator" => some (do
    checkFields op req ["I", "val", "default"]
    reply (FourValuedSignal.indicator (← stlIntervalField dops req "I") (← truthField req "val")
      (← truthField req "default")))
  | "uniformSignal" => some (do
    checkFields op req ["val"]
    reply (FourValuedSignal.uniformSignal (← truthField req "val")))
  | "fromKleeneSignal" => some (do
    checkFields op req ["sig"]
    reply (FourValuedSignal.fromKleeneSignal (FlatSignal.toKleene (← flatField dops req "sig"))))
  -- the conversion to a Kleene signal, CORA's error where a value is inconclusive and not mapped
  | "toKleeneSignal" => some (do
    checkFields op req ["sig", "mapInconclusiveTo"]
    let s ← sig?
    let k ← match ← aux_truthOpt req "mapInconclusiveTo" with
      | some m => pure (s.toKleeneSignal m)
      | none => match s.toKleeneSignal? with
        | some k => pure k
        | none => throw "toKleeneSignal: the signal is inconclusive at some time: give \
            mapInconclusiveTo (CORA:notDefined)"
    pure [("sig", printFlat dops (flatOfKleene k))])
  -- the value at a time, and the signal set on an interval
  | "at" => some (do
    checkFields op req ["sig", "t"]
    aux_value ((← sig?).at (← timeField dops req "t")))
  | "set" => some (do
    checkFields op req ["sig", "I", "value"]
    reply ((← sig?).set (← stlIntervalField dops req "I") (← truthField req "value")))
  | "merge" => some (do
    checkFields op req ["sig", "other"]
    reply ((← sig?).merge (FlatSignal.toFourValued (← flatField dops req "other"))))
  | "conclusiveInterval" => some (do
    checkFields op req ["sig", "ignore"]
    pure [("I", printStlInterval dops
      ((← sig?).conclusiveInterval (← stlIntervalField dops req "ignore")))])
  -- the logic at every time
  | "not" => some (do checkFields op req ["sig"]; reply (← sig?).not)
  | "and" => some (do
    checkFields op req ["sigs"]
    let sigs ← sigs?
    replyOpt (FourValuedSignal.and_ (ι := Fin sigs.size) fun i => sigs[i]))
  | "or" => some (do
    checkFields op req ["sigs"]
    let sigs ← sigs?
    replyOpt (FourValuedSignal.or_ (ι := Fin sigs.size) fun i => sigs[i]))
  | "combine" => some (do
    checkFields op req ["operation", "sigs"]
    let f ← aux_fourValuedFn (← strField req "operation")
    let sigs ← sigs?
    reply (FourValuedSignal.combine (ι := Fin sigs.size) (κ := Unit)
      (fun args _ => f (List.ofFn args)) (fun i => sigs[i]) ()))
  -- the runs of a value, and equality
  | "findIntervals" => some (do
    checkFields op req ["sig", "match"]
    pure [("intervals", printStlIntervals dops
      ((← sig?).findIntervals (← aux_truthOr req "match" FourValued.tt)))])
  | "isequal" => some (do
    checkFields op req ["sig", "other", "tol"]
    checkTol op req
    valueBool ((← sig?).eq (FlatSignal.toFourValued (← flatField dops req "other"))))
  -- the until, CORA.cpp's at `nearest`, the sound form at a sound dtype
  | "until" => some (do
    checkFields op req ["lhs", "I", "rhs"]
    let lhs := FlatSignal.toFourValued (← flatField dops req "lhs")
    let rhs := FlatSignal.toFourValued (← flatField dops req "rhs")
    let I ← stlIntervalField dops req "I"
    replyOpt (if dops.guaranteed then lhs.untilFloat I rhs else lhs.untilCora I rhs))
  -- the until without rounding: exact time stamps
  | "untilExact" => some (do
    checkFields op req ["lhs", "I", "rhs"]
    let lhs := FlatSignal.toFourValued (← flatField dops req "lhs")
    let rhs := FlatSignal.toFourValued (← flatField dops req "rhs")
    match lhs.untilExact (← stlIntervalField dops req "I") rhs with
    | some s => pure [("sig", aux_printExact (flatOfFourValued s))]
    | none => throw "untilExact: the inconclusive part is not Boolean (CORA:notDefined)")
  | _ => none

/-- `op` of `tentativeKleeneSignal.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleTentativeKleeneSignalOp (dops : DtypeOps 𝕋) (op : String) (req : Json) :
    Option Resp :=
  let sig? : Except String (TentativeKleeneSignal 𝕋) := do
    pure ⟨FlatSignal.toBool (← flatField dops req "canBeTrue"),
      FlatSignal.toBool (← flatField dops req "canBeFalse")⟩
  let reply (s : TentativeKleeneSignal 𝕋) : Resp :=
    pure [("canBeTrue", printFlat dops (flatOfBool s.canBeTrue)),
      ("canBeFalse", printFlat dops (flatOfBool s.canBeFalse))]
  let replyFour (s : FourValuedSignal 𝕋) : Resp :=
    pure [("sig", printFlat dops (flatOfFourValued s))]
  match op with
  -- the constructors
  | "tentativeKleeneSignal" => some (do
    checkFields op req ["canBeTrue", "canBeFalse"]; reply (← sig?))
  | "emptySignal" => some (do checkFields op req []; reply TentativeKleeneSignal.emptySignal)
  -- an observation, and an interval made invalid
  | "observe" => some (do
    checkFields op req ["canBeTrue", "canBeFalse", "I", "value"]
    reply ((← sig?).observe (← stlIntervalField dops req "I") (← truthField req "value")))
  | "setInvalid" => some (do
    checkFields op req ["canBeTrue", "canBeFalse", "I"]
    reply ((← sig?).setInvalid (← stlIntervalField dops req "I")))
  -- the four-valued reading, on an interval or everywhere
  | "getInterval" => some (do
    checkFields op req ["canBeTrue", "canBeFalse", "I"]
    replyFour ((← sig?).getInterval (← stlIntervalField dops req "I")))
  | "toFourValued" => some (do
    checkFields op req ["canBeTrue", "canBeFalse"]; replyFour (← sig?).toFourValued)
  | _ => none

/-- Every op of `pointSegmentSignal.`, without the prefix. -/
def pointSegmentSignalOpNames : List String :=
  [ "pointSegmentSignal", "indicator", "uniformSignal", "at", "set", "not", "and", "or", "combine",
    "findIntervals", "findLast", "allTrue", "anyTrue", "cutAtFirstFallingEdge", "isequal",
    "until", "untilExact" ]

/-- Every op of `kleeneSignal.`, without the prefix. -/
def kleeneSignalOpNames : List String :=
  [ "kleeneSignal", "indicator", "uniformSignal", "fromBoolSignal", "toBoolSignal", "at", "set",
    "not", "and", "or", "combine", "findIntervals", "isequal", "until", "untilExact", "evaluate" ]

/-- Every op of `fourValuedSignal.`, without the prefix. -/
def fourValuedSignalOpNames : List String :=
  [ "fourValuedSignal", "indicator", "uniformSignal", "fromKleeneSignal", "toKleeneSignal", "at",
    "set", "merge", "conclusiveInterval", "not", "and", "or", "combine", "findIntervals",
    "isequal", "until", "untilExact" ]

/-- Every op of `tentativeKleeneSignal.`, without the prefix. -/
def tentativeKleeneSignalOpNames : List String :=
  [ "tentativeKleeneSignal", "emptySignal", "observe", "setInvalid", "getInterval",
    "toFourValued" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
