import CORALean.ContSet.Interval.Float.Instances
import CORALean.Examples.Oracle.Ops.Interfaces
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.Examples.Oracle.Ops.StlCodec
import CORALean.Global.Float.DecidableToReal
import CORALean.Global.Float.TimeOrder
import CORALean.Specification.AtomicProposition.AtomicProposition
import CORALean.Specification.FiniteSignal.Operations.Mk
import CORALean.Specification.FourValued.Operations.Basic
import CORALean.Specification.FourValuedSignal.FourValuedSignal
import CORALean.Specification.Kleene.Instances
import CORALean.Specification.Kleene.Operations.Basic
import CORALean.Specification.KleeneSignal.KleeneSignal
import CORALean.Specification.PointSegmentSignal.Operations.At

/-!
# The wire format of the logic signals

A truth value is CORA's code (Boolean `0..1`, Kleene `0..2`, four-valued `0..3`, `False` first,
`True` last). A signal over `[0, ∞)` is CORA.cpp's minimal `{"timePoints", "values"}`, two values
per time point; a finite signal is `{"time", "value"}`. A Kleene signal of CORALean is two Boolean
ones and a four-valued one a Kleene one and a Boolean one: a wire signal is split into them by its
value (`FlatSignal.part`), and read back on their merged time points, made minimal
(`flatOfParts`). The minimal form is unique, so a reply is CORA.cpp's when the values agree.

## Inputs
* `V` – the truth values
* `s` – a signal of a request
## Output
* the signal, or the reply field of one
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


/-- Booleans: `0` false, `1` true. -/
instance : WireTruth Bool where
  code b := if b then 1 else 0
  ofCode? | 0 => some false | 1 => some true | _ => none
  kind := "Boolean (0 or 1)"

/-- Kleene values: `0` false, `1` unknown, `2` true. -/
instance : WireTruth Kleene where
  code := Kleene.code
  ofCode? | 0 => some .ff | 1 => some .uu | 2 => some .tt | _ => none
  kind := "Kleene (0 false, 1 unknown, 2 true)"

/-- Four-valued: `0` false, `1` unknown, `2` inconclusive, `3` true. -/
instance : WireTruth FourValued where
  code := FourValued.code
  ofCode? | 0 => some .ff | 1 => some .uu | 2 => some .ii | 3 => some .tt | _ => none
  kind := "four-valued (0 false, 1 unknown, 2 inconclusive, 3 true)"

/-- CORA.cpp's representation of a signal over `[0, ∞)`: the time points and two values each. -/
structure FlatSignal (𝕋 V : Type) where
  times : List 𝕋
  values : List V


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Strictly increasing, compared exactly. -/
private def aux_increasing : List 𝕋 → Bool
  | a :: b :: rest => !(ExactLe.le b a) && aux_increasing (b :: rest)
  | _ => true

/-- The sorted union of two increasing lists of times, a time in both once. -/
private def aux_mergeTimes : List 𝕋 → List 𝕋 → List 𝕋
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if ExactLe.le x y && ExactLe.le y x then x :: aux_mergeTimes xs ys
    else if ExactLe.le x y then x :: aux_mergeTimes xs (y :: ys)
    else y :: aux_mergeTimes (x :: xs) ys
termination_by xs ys => xs.length + ys.length

/-- The value of a Boolean signal on the open interval after the time `g`. -/
private def aux_after (s : PointSegmentSignal 𝕋) (g : 𝕋) : Bool :=
  s.values.getD (2 * (s.timePoints.takeWhile (fun t => ExactLe.le t g)).length - 1) false


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA.cpp's `priv_normalized`: the time points after `0` dropped whose value equals both
intervals around them. -/
def FlatSignal.normalize {V : Type} [DecidableEq V] (s : FlatSignal 𝕋 V) : FlatSignal 𝕋 V :=
  let pieces := (List.range s.times.length).filterMap fun i =>
    match s.times[i]?, s.values[2 * i]?, s.values[2 * i + 1]? with
    | some t, some a, some b =>
      if 0 < i ∧ s.values[2 * i - 1]? = some a ∧ b = a then none else some (t, a, b)
    | _, _, _ => none
  ⟨pieces.map (·.1), pieces.flatMap fun p => [p.2.1, p.2.2]⟩

/-- The minimal Boolean signal of the times with the value `p v` for each value `v`. -/
def FlatSignal.part {V : Type} (s : FlatSignal 𝕋 V) (p : V → Bool) : PointSegmentSignal 𝕋 :=
  let n := FlatSignal.normalize ⟨s.times, s.values.map p⟩
  ⟨n.times, n.values⟩

/-- The signal of `f` of the parts' values, on their merged time points, made minimal. -/
def flatOfParts {V : Type} [DecidableEq V] (parts : List (PointSegmentSignal 𝕋))
    (f : List Bool → V) : FlatSignal 𝕋 V :=
  let grid := parts.foldl (fun acc p => aux_mergeTimes acc p.timePoints) []
  let values := grid.flatMap fun g => [f (parts.map (·.at g)), f (parts.map (aux_after · g))]
  FlatSignal.normalize ⟨grid, values⟩

/-- A truth value of the request. -/
def parseTruth {V : Type} [WireTruth V] (name : String) (j : Json) : Except String V := do
  let n ← match j.getBool?, j.getNat? with
    | .ok b, _ => pure (if b then 1 else 0)
    | _, .ok k => pure k
    | _, _ => throw s!"field `{name}` must be a {WireTruth.kind V} value"
  match WireTruth.ofCode? n with
  | some v => pure v
  | none => throw s!"field `{name}` must be a {WireTruth.kind V} value, not {n}"

/-- The truth value field `name` of `req`. -/
def truthField {V : Type} [WireTruth V] (req : Json) (name : String) : Except String V := do
  parseTruth name (← field req name)

/-- A truth value of a reply. -/
def printTruth {V : Type} [WireTruth V] (v : V) : Json := Lean.toJson (WireTruth.code v)

/-- A signal of the request, checked as CORA.cpp's constructor checks it. -/
def parseFlat {V : Type} [WireTruth V] [DecidableEq V] (dops : DtypeOps 𝕋) (name : String)
    (j : Json) : Except String (FlatSignal 𝕋 V) := do
  let times ← (← arrField j "timePoints").toList.mapM fun t => do
    dops.readExact s!"{name}.timePoints" (← scalarField (Json.mkObj [("t", t)]) "t")
  let values ← (← arrField j "values").toList.mapM (parseTruth s!"{name}.values")
  let ctor := "(CORA:wrongInputInConstructor)"
  if times.isEmpty || values.length ≠ 2 * times.length then
    throw s!"`{name}`: there must be time points and two values for each {ctor}"
  match times with
  | t0 :: _ =>
    if !(ExactLe.le t0 zero && ExactLe.le zero t0) then
      throw s!"`{name}`: the first time point must be 0 {ctor}"
  | [] => pure ()
  if !(aux_increasing times) then
    throw s!"`{name}`: the time points must be increasing {ctor}"
  let s : FlatSignal 𝕋 V := ⟨times, values⟩
  if (FlatSignal.normalize s).times.length ≠ times.length then
    throw s!"`{name}`: a time point after 0 must differ from an interval next to it {ctor}"
  pure s

/-- The signal field `name` of `req`. -/
def flatField {V : Type} [WireTruth V] [DecidableEq V] (dops : DtypeOps 𝕋) (req : Json)
    (name : String) : Except String (FlatSignal 𝕋 V) := do
  parseFlat dops name (← field req name)

/-- A signal of a reply. -/
def printFlat {V : Type} [WireTruth V] (dops : DtypeOps 𝕋) (s : FlatSignal 𝕋 V) : Json :=
  Json.mkObj [("timePoints", Json.arr (s.times.toArray.map (Json.str ∘ dops.showExact))),
    ("values", Json.arr (s.values.toArray.map printTruth))]

/-- A Boolean signal of CORALean, read from the wire. -/
def FlatSignal.toBool (s : FlatSignal 𝕋 Bool) : PointSegmentSignal 𝕋 := ⟨s.times, s.values⟩

/-- A Boolean signal of CORALean, on the wire. -/
def flatOfBool (s : PointSegmentSignal 𝕋) : FlatSignal 𝕋 Bool :=
  FlatSignal.normalize ⟨s.timePoints, s.values⟩

/-- A Kleene signal of CORALean: the `True` times and the `Unknown` times. -/
def FlatSignal.toKleene (s : FlatSignal 𝕋 Kleene) : KleeneSignal 𝕋 :=
  ⟨s.part (· == .tt), s.part (· == .uu)⟩

/-- A Kleene signal of CORALean, on the wire. -/
def flatOfKleene (s : KleeneSignal 𝕋) : FlatSignal 𝕋 Kleene :=
  flatOfParts [s.signal, s.isUnknown] fun bs => Kleene.ofBoolUnk (bs.getD 0 false) (bs.getD 1 false)

/-- A four-valued signal of CORALean: its Kleene reading and the `Inconclusive` times. -/
def FlatSignal.toFourValued (s : FlatSignal 𝕋 FourValued) : FourValuedSignal 𝕋 :=
  ⟨FlatSignal.toKleene ⟨s.times, s.values.map FourValued.toKleene⟩, s.part (· == .ii)⟩

/-- A four-valued signal of CORALean, on the wire. -/
def flatOfFourValued (s : FourValuedSignal 𝕋) : FlatSignal 𝕋 FourValued :=
  flatOfParts [s.signal.signal, s.signal.isUnknown, s.isInconclusive] fun bs =>
    FourValued.ofKleeneInc (Kleene.ofBoolUnk (bs.getD 0 false) (bs.getD 1 false)) (bs.getD 2 false)

/-- A finite signal of the request, checked as CORA.cpp's constructor checks it. -/
def parseFinite {V : Type} [WireTruth V] [DecidableEq V] (dops : DtypeOps 𝕋) (name : String)
    (j : Json) : Except String (FiniteSignal 𝕋 V) := do
  let time ← (← arrField j "time").toList.mapM fun t => do
    dops.readExact s!"{name}.time" (← scalarField (Json.mkObj [("t", t)]) "t")
  let value ← (← arrField j "value").toList.mapM (parseTruth s!"{name}.value")
  match FiniteSignal.mk? time value with
  | some s => pure s
  | none => throw s!"`{name}`: the times must be non-negative and increasing, as many as the \
      values, and no two neighbouring values equal (CORA:wrongInputInConstructor)"

/-- The finite signal field `name` of `req`. -/
def finiteField {V : Type} [WireTruth V] [DecidableEq V] (dops : DtypeOps 𝕋) (req : Json)
    (name : String) : Except String (FiniteSignal 𝕋 V) := do
  parseFinite dops name (← field req name)

/-- A finite signal of a reply. -/
def printFinite {V : Type} [WireTruth V] (dops : DtypeOps 𝕋) (s : FiniteSignal 𝕋 V) : Json :=
  Json.mkObj [("time", Json.arr (s.time.toArray.map (Json.str ∘ dops.showExact))),
    ("value", Json.arr (s.value.toArray.map printTruth))]

/-- The interval field `name` of `req`. -/
def stlIntervalField (dops : DtypeOps 𝕋) (req : Json) (name : String) :
    Except String (STLInterval 𝕋) := do
  parseStlInterval dops (← field req name)

/-- A list of intervals of a reply. -/
def printStlIntervals (dops : DtypeOps 𝕋) (Is : List (STLInterval 𝕋)) : Json :=
  Json.arr (Is.toArray.map (printStlInterval dops))

/-- A time of the request, `t ≥ 0` as CORA.cpp checks it. -/
def timeField (dops : DtypeOps 𝕋) (req : Json) (name : String) : Except String 𝕋 := do
  let t ← dops.readExact name (← scalarField req name)
  if !(ExactLe.le zero t) then throw s!"`{name}`: the time must be non-negative (CORA:wrongValue)"
  pure t

open CORALean.Float in
/-- An atomic proposition `{"name","set","dims","locs"}` of the request with its name, over `n`
coordinates. -/
def parseBoxAp (dops : DtypeOps 𝕋) (n : Nat) (j : Json) :
    Except String (String × AtomicProposition ℐ𝒱[𝕋] n) := do
  let name ← strField j "name"
  let b ← parseBox dops.readExact (← field j "set")
  -- the coordinates read, by default the first ones
  let dims ← match fieldOpt j "dims" with
    | none => pure (List.range b.n)
    | some _ => (← arrField j "dims").toList.mapM fun d => match d.getNat? with
      | .ok k => pure k
      | .error _ => throw s!"`{name}`: `dims` must be natural numbers"
  let locs ← match fieldOpt j "locs" with
    | none => pure []
    | some _ => (← arrField j "locs").toList.mapM fun d => match d.getNat? with
      | .ok k => pure k
      | .error _ => throw s!"`{name}`: `locs` must be natural numbers"
  if h : dims.length = b.n ∧ ∀ d ∈ dims, d < n then
    let read : Fin b.n → Fin n := fun i =>
      ⟨dims[i.val]'(by omega), h.2 _ (List.getElem_mem _)⟩
    pure (name, ⟨b.n, b.I, read, locs⟩)
  else throw s!"`{name}`: `dims` must name one of the {n} coordinates per dimension of the set"

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
