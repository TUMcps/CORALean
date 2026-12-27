import CORALean.Examples.Oracle.Ops.AnalyzerOps
import CORALean.Specification.OnlineReachSetAnalyzer.Operations.ForcePropagationFloat
import CORALean.Specification.OnlineReachSetAnalyzer.Operations.GetVerdict
import CORALean.Specification.OnlineReachSetAnalyzer.Operations.Mk
import CORALean.Specification.OnlineReachSetAnalyzer.Operations.ObserveSetFloat

/-!
# The online analyzer ops: CORA's onlineReachSetAnalyzer on boxes

`onlineReachSetAnalyzer.<name>` runs CORALean's float definitions
(Specification/OnlineReachSetAnalyzer/Operations/) on boxes: `mk?` of the desugared formula
`phi`, `observeSetFloat` of each observation in `obs`, `forcePropagationFloat` if `force`, then
`getVerdict`. The four names serve the same run. Times are compared exactly, which
`observeSetFloat_sound` needs; `eps` other than `0`, CORA's tolerance for a tie, is served at
`nearest` only. The wire format is in experiments/oracle/README.md.

## Inputs
* `dops` – dtype operations
* `op` – op name, without the prefix
* `req` – request

## Output
* the op's reply
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   27-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps SoundFloatArithmetic
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A formula of the request over the propositions `aps` (see the module docstring). -/
private partial def aux_parseFormula (dops : DtypeOps 𝕋) {n : Nat}
    (aps : List (String × AtomicProposition ℐ𝒱[𝕋] n)) (j : Json) :
    Except String (OnlineReachSetAnalyzer.Formula 𝕋 (AtomicProposition ℐ𝒱[𝕋] n)) := do
  let op ← strField j "op"
  let args : List Json := (((fieldOpt j "args").bind (·.getArr?.toOption)).getD #[]).toList
  let sub := aux_parseFormula dops aps
  match op, args with
  | "true", [] => pure .tt
  | "false", [] => pure .ff
  | "ap", [] =>
    let k ← strField j "name"
    match aps.lookup k with
    | some a => pure (.ap k a)
    | none => throw s!"no proposition `{k}` in `aps`"
  | "not", [a] => pure (.not (← sub a))
  | "and", [a, b] => pure (.and (← sub a) (← sub b))
  | "or", [a, b] => pure (.or (← sub a) (← sub b))
  | "until", [a, b] => pure (.until (← parseStlInterval dops (← field j "I")) (← sub a) (← sub b))
  | _, _ => throw s!"unknown formula `{op}` or wrong number of arguments (desugar it first)"

/-- The box instances, fixed to the family `ℐ𝒱[𝕋]` (search cannot read it off a lambda). -/
private instance boxContains (k : Nat) : Contains (Interval (Vec 𝕋 k)) (Interval (Vec 𝕋 k)) :=
  containsBoxOuter (S := ℐ𝒱[𝕋])

private instance boxDisjoint (k : Nat) : IsDisjoint (Interval (Vec 𝕋 k)) (Interval (Vec 𝕋 k)) :=
  isDisjointBoxOuter (S := ℐ𝒱[𝕋])

/-- An operation's result, or CORA's error. -/
private def aux_some {α : Type} (op what : String) : Option α → Except String α
  | some a => pure a
  | none => throw s!"{op}: {what} (CORA:wrongValue)"

/-- The analyzer of `phi`, `observeSetFloat` of every observation, `forcePropagationFloat` if
`force`, and the verdict (`observeSetFloat_sound`). -/
private def aux_run (dops : DtypeOps 𝕋) (op : String) (req : Json) : Resp := do
  checkFields op req ["n", "aps", "phi", "propFreq", "drop", "eps", "obs", "force"]
  let n ← natField req "n"
  let aps ← (← arrField req "aps").toList.mapM (parseBoxAp dops n)
  let φ ← aux_parseFormula dops aps (← field req "phi")
  -- the analyzer of the formula
  let freq ← natField req "propFreq"
  let drop ← boolFieldOr req "drop" true
  let eps ← match fieldOpt req "eps" with
    | none => pure FloatOps.zero
    | some _ => do dops.readExact "eps" (← scalarField req "eps")
  if dops.guaranteed && !(FloatOps.le eps FloatOps.zero && FloatOps.le FloatOps.zero eps) then
    throw s!"{op}: at the guaranteed dtype `{dops.label}` ties are exact, `eps` must be 0"
  let obj ← aux_some op "no analyzer of the formula"
    (OnlineReachSetAnalyzer.mk? (S := ℐ𝒱[𝕋]) (d := n) φ freq drop)
  -- the observations in turn, then the forced propagation
  let obs ← (← arrField req "obs").toList.mapM fun o => do
    pure (← parseIntervalVecFixed dops.readExact n (← field o "set"),
      ← parseStlInterval dops (← field o "I"), ← natField o "loc")
  let obj ← aux_some op "an observation fails" (obs.foldlM (fun obj o =>
    obj.observeSetFloat eps o.1 o.2.1 o.2.2) obj)
  let obj ← if ← boolFieldOr req "force" false then
      aux_some op "the propagation fails" (obj.forcePropagationFloat eps)
    else pure obj
  let v ← aux_some op "an analyzer without nodes" obj.getVerdict
  pure [("verdict", printTruth v), ("numObservations", Lean.toJson obj.numObservations)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `op` of `onlineReachSetAnalyzer.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleOnlineReachSetAnalyzerOp (dops : DtypeOps 𝕋) (op : String) (req : Json) :
    Option Resp :=
  match op with
  | "onlineReachSetAnalyzer" | "observeSet" | "forcePropagation" | "getVerdict" =>
    some (aux_run dops op req)
  | _ => none

/-- Every op of `onlineReachSetAnalyzer.`, without the prefix. -/
def onlineReachSetAnalyzerOpNames : List String :=
  [ "onlineReachSetAnalyzer", "observeSet", "forcePropagation", "getVerdict" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
