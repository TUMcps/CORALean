import CORALean.Examples.Oracle.Ops.SignalCodec
import CORALean.Specification.Instances
import CORALean.Specification.ReachSetAnalyzer.Operations.Analyze
import CORALean.Specification.ReachSetAnalyzer.Operations.Mk
import CORALean.Specification.TrajectoryAnalyzer.Operations.Analyze

/-!
# The analyzer ops: CORA's trajectoryAnalyzer and reachSetAnalyzer on boxes

`trajectoryAnalyzer.analyze` and `reachSetAnalyzer.<name>` run CORALean's definitions
(Specification/TrajectoryAnalyzer/, Specification/ReachSetAnalyzer/) with every set a box of
`ℐ𝒱[𝕋]`, tested by the box instances of Specification/Instances (`Contains` exact, `IsDisjoint`
exact up to one margin). Locations and parents are CORA's numbers, from 1; the wire formats of
propositions, steps and branches are in experiments/oracle/README.md. The times are compared
exactly, so nothing rounds.

## Inputs
* `dops` – dtype operations
* `op` – op name, without the prefix
* `req` – request

## Output
* the op's reply
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps SoundFloatArithmetic
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The propositions `aps` of the request. -/
private def aux_aps (dops : DtypeOps 𝕋) (n : Nat) (req : Json) :
    Except String (List (String × AtomicProposition ℐ𝒱[𝕋] n)) := do
  (← arrField req "aps").toList.mapM (parseBoxAp dops n)

/-- A box of dimension `n`, the field `name` of `j`. -/
private def aux_box (dops : DtypeOps 𝕋) (n : Nat) (j : Json) (name : String) :
    Except String (Interval (Vec 𝕋 n)) := do
  parseIntervalVecFixed dops.readExact n (← field j name)

/-- A step `{"set","lo","hi"}` of a branch. -/
private def aux_step (dops : DtypeOps 𝕋) (n : Nat) (j : Json) :
    Except String (ReachSetAnalyzer.TimedSet 𝕋 ℐ𝒱[𝕋] n) := do
  pure ⟨← aux_box dops n j "set", ⟨← timeField dops j "lo", ← timeField dops j "hi"⟩⟩

/-- A branch `{"parent","loc","sets"}` of a reachable set. -/
private def aux_entry (dops : DtypeOps 𝕋) (n : Nat) (j : Json) :
    Except String (ReachSetAnalyzer.Entry 𝕋 ℐ𝒱[𝕋] n) := do
  pure ⟨← natField j "parent", ← natField j "loc",
    (← (← arrField j "sets").toList.mapM (aux_step dops n))⟩

/-- The signals of the propositions by name. -/
private def aux_printSigs {V : Type} [WireTruth V] (dops : DtypeOps 𝕋)
    (sigs : List (String × FiniteSignal 𝕋 V)) : Json :=
  Json.mkObj (sigs.map fun p => (p.1, printFinite dops p.2))

/-- An operation's result, or CORA's error. -/
private def aux_some {α : Type} (op : String) : Option α → Except String α
  | some a => pure a
  | none => throw s!"{op}: CORA throws: a negative duration, a time interval of at most one \
      point, or a parent that is no earlier branch (CORA:wrongValue)"

/-- The box instances, fixed to the family `ℐ𝒱[𝕋]` (search cannot read it off a lambda). -/
private instance boxContains (k : Nat) : Contains (Interval (Vec 𝕋 k)) (Interval (Vec 𝕋 k)) :=
  containsBoxOuter (S := ℐ𝒱[𝕋])

private instance boxDisjoint (k : Nat) : IsDisjoint (Interval (Vec 𝕋 k)) (Interval (Vec 𝕋 k)) :=
  isDisjointBoxOuter (S := ℐ𝒱[𝕋])


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `op` of `trajectoryAnalyzer.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleTrajectoryAnalyzerOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  -- the analyzer of a simulation, analyzed: x has one row per time point
  | "analyze" => some (do
    checkFields op req ["n", "aps", "t", "x", "loc"]
    let n ← natField req "n"
    let aps ← aux_aps dops n req
    let t ← (← arrField req "t").toList.mapM fun j => do
      dops.readExact "t" (← scalarField (Json.mkObj [("t", j)]) "t")
    let X ← parseMatDyn dops.readExact (← field req "x")
    let loc ← match fieldOpt req "loc" with
      | none => pure []
      | some _ => (← arrField req "loc").toList.mapM fun d => match d.getNat? with
        | .ok k => pure k
        | .error _ => throw "`loc` must be natural numbers"
    if hX : X.c = n ∧ X.r = t.length ∧ 2 ≤ t.length then
      -- CORA's x(:,l,s): the state of the l-th time point, from 1
      let x : ℕ → ℕ → Vec 𝕋 n := fun l _ => fun k =>
        if h : l - 1 < X.r then X.M ⟨l - 1, h⟩ (k.cast hX.1.symm) else zero
      let obj : TrajectoryAnalyzer 𝕋 𝕋 ℐ𝒱[𝕋] n := ⟨aps, ⟨t, x, loc⟩⟩
      pure [("sigs", aux_printSigs dops (← aux_some op (obj.analyze 1)))]
    else throw s!"{op}: give x as (m, n) and t with m ≥ 2 time points")
  | _ => none

/-- Every op of `trajectoryAnalyzer.`, without the prefix. -/
def trajectoryAnalyzerOpNames : List String := [ "analyze" ]

/-- `op` of `reachSetAnalyzer.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleReachSetAnalyzerOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  -- the analyzer of the request: the propositions, the duration and the masks
  let mk (more : List String) : Except String (Σ n : Nat, ReachSetAnalyzer 𝕋 ℐ𝒱[𝕋] n) := do
    checkFields op req (["n", "aps", "dur", "masks"] ++ more)
    let n ← natField req "n"
    let masks ← match fieldOpt req "masks" with
      | none => pure []
      | some m => match m.getObj? with
        | .ok kvs => kvs.toList.mapM fun ⟨k, v⟩ => do pure (k, ← parseFinite dops k v)
        | .error _ => throw "`masks` must map names to signals"
    let dur ← dops.readExact "dur" (← scalarField req "dur")
    pure ⟨n, ← aux_some op (ReachSetAnalyzer.mk? (← aux_aps dops n req) dur masks)⟩
  -- the steps `{"set","loc","lo","hi"}` analyzed in turn, then the signals
  let steps : Resp := do
    let ⟨n, obj⟩ ← mk ["steps"]
    let steps ← match fieldOpt req "steps" with
      | none => pure []
      | some _ => (← arrField req "steps").toList.mapM fun j => do
        pure (← aux_box dops n j "set", ← natField j "loc", ← timeField dops j "lo",
          ← timeField dops j "hi")
    let obj ← aux_some op (steps.foldlM (fun obj s =>
      obj.analyzeTimeInterval (𝕋 := 𝕋) s.1 s.2.1 s.2.2.1 s.2.2.2) obj)
    pure [("sigs", aux_printSigs dops (← aux_some op obj.signals))]
  match op with
  -- the constructor, the steps and the signals
  | "reachSetAnalyzer" => some (do
    let ⟨_, obj⟩ ← mk []
    pure [("sigs", aux_printSigs dops (← aux_some op obj.signals))])
  | "analyzeTimeInterval" | "signals" => some steps
  -- one branch, and the tree of branches
  | "analyzeSingle" => some (do
    let ⟨n, obj⟩ ← mk ["R"]
    let e ← aux_entry dops n (← field req "R")
    let obj ← aux_some op (obj.analyzeSingle (𝕋 := 𝕋) e)
    pure [("sigs", aux_printSigs dops (← aux_some op obj.signals))])
  | "analyze" => some (do
    let ⟨n, obj⟩ ← mk ["R"]
    let R ← (← arrField req "R").toList.mapM (aux_entry dops n)
    -- a parent must be an earlier branch, as CORA.cpp checks
    if !(R.zipIdx.all fun (e, i) => e.parent ≤ i) then
      throw s!"{op}: a parent must be an earlier branch or 0 (CORA:wrongValue)"
    let out ← aux_some op (obj.analyze (𝕋 := 𝕋) R)
    pure [("branches", Json.arr (out.map (aux_printSigs dops)).toArray)])
  | _ => none

/-- Every op of `reachSetAnalyzer.`, without the prefix. -/
def reachSetAnalyzerOpNames : List String :=
  [ "reachSetAnalyzer", "analyzeTimeInterval", "analyzeSingle", "analyze", "signals" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
