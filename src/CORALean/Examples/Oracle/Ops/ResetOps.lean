import CORALean.HybridDynamics.Parallel.Operations.StateBinds
import CORALean.HybridDynamics.Operations.LinearResetLift
import CORALean.HybridDynamics.Operations.LinearResetLiftInput
import CORALean.HybridDynamics.Operations.LinearResetNonlinearResetCora
import CORALean.HybridDynamics.Operations.LinearResetResolveCora
import CORALean.HybridDynamics.Operations.LinearResetSynchronizeCora
import CORALean.HybridDynamics.Operations.NonlinearResetLiftCora
import CORALean.HybridDynamics.Operations.NonlinearResetResolveCora
import CORALean.HybridDynamics.Operations.NonlinearResetSynchronizeCora
import CORALean.HybridDynamics.Parallel.Operations.MergeFlowsLinearCora
import CORALean.HybridDynamics.Parallel.Operations.MergeTransitionSetsCora
import CORALean.Examples.Oracle.Ops.ExprOps
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# `linearReset.*`, `nonlinearReset.*`, `parallelHybridAutomaton.*`: CORA.cpp's reset algebra

The composition of resets and of the locations of a parallel hybrid automaton in CORA.cpp's order,
at `nearest` only. The linear ops reply `A`, `B` (with inputs) and `c`, or the expressions `f`;
`nonlinearReset.*` take a `global.expr` `program` and step indices and reply the trees `f` or
`raised`; `parallelHybridAutomaton.*` take `N` and the `components` in their locations. A bind is
`[c, i]`: output `i` of component `c`, or global input `i` if `c` is `-1`. Fields: the README.

## Inputs
* `dops` – dtype operations
* `op` – op name inside the family
* `req` – request

## Output
* the response fields or an error message; `none` for a name this file does not serve
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The refusal at a guaranteed dtype: these ops round to nearest in CORA.cpp's order. -/
private def aux_requireNearest (dops : DtypeOps 𝕋) (op : String) : Except String Unit :=
  if dops.guaranteed then
    throw s!"{op}: not served at the guaranteed dtype `{dops.label}`: CORA.cpp's order at \
      round-to-nearest, no enclosure; use dtype `nearest`"
  else pure ()

/-- A matrix of the wire of the shape `r × c`. -/
private def aux_mat (dops : DtypeOps 𝕋) (r c : Nat) (name : String) (j : Json) :
    Except String (Mat 𝕋 r c) := do
  let ⟨r', M⟩ ← parseMatColsFixed dops.readExact c j
  if h : r' = r then pure (h ▸ M) else throw s!"`{name}` has {r'} rows, expected {r}"

/-- The columns of the matrix `name` of `j`, `0` without one. -/
private def aux_cols (j : Json) (name : String) : Nat :=
  ((fieldOpt j name).bind fun m => (natField m "cols").toOption).getD 0

/-- The matrix `name` of `j` with `r` rows and `c` columns, zero without one. -/
private def aux_matOr0 (dops : DtypeOps 𝕋) (r c : Nat) (name : String) (j : Json) :
    Except String (Mat 𝕋 r c) :=
  match fieldOpt j name with
  | none => pure fun _ _ => zero
  | some m => aux_mat dops r c name m

/-- The vector `name` of `j` of the length `n`, if `j` has it. -/
private def aux_optVec (dops : DtypeOps 𝕋) (n : Nat) (name : String) (j : Json) :
    Except String (Option (Vec 𝕋 n)) :=
  match fieldOpt j name with
  | none => pure none
  | some v => some <$> parseVecFixed dops.readExact n v

/-- The boolean `name` of `j`, `false` without one. -/
private def aux_bool (j : Json) (name : String) : Bool :=
  (fieldOpt j name >>= (·.getBool? |>.toOption)).getD false

/-- The binds of the slots of every component: `[c, i]`, `c = -1` a global input. -/
private def aux_binds (j : Json) (name : String) :
    Except String (List (List (Option Nat × Nat))) := do
  (← arrField j name).toList.mapM fun comp => do
    let some slots := comp.getArr?.toOption | throw s!"`{name}`: a list per component"
    slots.toList.mapM fun b => do
      let some pair := b.getArr?.toOption | throw s!"`{name}`: a bind is `[c, i]`"
      let c ← match (pair.getD 0 Json.null).getInt? with
        | .ok c => pure c
        | .error _ => throw s!"`{name}`: a component"
      let i ← match (pair.getD 1 Json.null).getNat? with
        | .ok i => pure i
        | .error _ => throw s!"`{name}`: an index"
      pure (if c < 0 then (none, i) else (some c.toNat, i))

/-- The number of global inputs: the largest global index plus one. -/
private def aux_globals (binds : List (Option Nat × Nat)) : Nat :=
  binds.foldl (fun g b => if b.1.isNone then max g (b.2 + 1) else g) 0

/-- `A`, `B` if there are inputs, and `c` if there is one, for the wire. -/
private def aux_reset (dops : DtypeOps 𝕋) {q n m : Nat} (A : Mat 𝕋 q n) (B : Mat 𝕋 q m)
    (c : Option (Vec 𝕋 q)) : List (String × Json) :=
  [("A", printMat dops.showExact A)] ++
    (if m > 0 then [("B", printMat dops.showExact B)] else []) ++
    (c.map fun c => [("c", printVec dops.showExact c)]).getD []

/-- The expressions of the step indices `name` of a built program. -/
private def aux_exprs (program : Array (Except String (ExprData 𝕋))) (j : Json) (name : String) :
    Except String (Except String (List (ExprData 𝕋))) := do
  let ids ← natArrField j name
  pure (ids.toList.mapM fun k => program.getD k (.error s!"`{name}`: no step {k}"))

/-- The expressions for the wire: `f` and `raised`. -/
private def aux_trees (dops : DtypeOps 𝕋) : Except String (List (ExprData 𝕋)) → List (String × Json)
  | .ok f => [("raised", Json.null), ("f", Json.arr (f.toArray.map (Json.str ∘ exprTreeText dops)))]
  | .error e => [("raised", Json.str e)]

/-- The binds of `name` as a function out of `Fin m`, below `bound`. -/
private def aux_index (j : Json) (name : String) (m bound : Nat) :
    Except String (Fin m → Fin bound) := do
  let ⟨m', f⟩ ← indexArrField j name bound
  if h : m' = m then pure (h ▸ f) else throw s!"`{name}` has {m'} entries, expected {m}"


/-- `linearReset.lift`: `LinearReset.lift` and `LinearReset.liftInput`. -/
private def aux_linearLift (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "lift" req ["A", "B", "c", "N", "M", "stateBind", "inputBind", "identity"]
  let jA ← field req "A"
  let n ← natField jA "cols"
  let A ← aux_mat dops n n "A" jA
  let m := aux_cols req "B"
  let B ← aux_matOr0 dops n m "B" req
  let c := (← aux_optVec dops n "c" req).getD fun _ => zero
  let (N, M) := (← natField req "N", ← natField req "M")
  let sb ← aux_index req "stateBind" n N
  let ib ← aux_index req "inputBind" m M
  let Ac := LinearReset.lift A c N sb (aux_bool req "identity")
  pure (aux_reset dops Ac.1 (LinearReset.liftInput B N M sb ib) (some Ac.2))

/-- `linearReset.synchronize`: `LinearReset.synchronizeCora`. -/
private def aux_linearSynchronize (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "synchronize" req ["resets", "idStates"]
  let resets ← arrField req "resets"
  let some r0 := resets[0]? | throw "synchronize needs at least one reset"
  let q ← natField (← field r0 "A") "rows"
  let n ← natField (← field r0 "A") "cols"
  let m := aux_cols r0 "B"
  let parsed ← resets.mapM fun r => do
    pure (← aux_mat dops q n "A" (← field r "A"), ← aux_matOr0 dops q m "B" r,
      ← aux_optVec dops q "c" r)
  let ⟨_, ids⟩ ← indexArrField req "idStates" q
  let idStates : Finset (Fin q) := Finset.univ.filter fun i => (List.finRange _).any (ids · = i)
  let pick := fun j : Fin parsed.size => parsed[j]
  let out := LinearReset.synchronizeCora (fun j => (pick j).1) (fun j => (pick j).2.1)
    (fun j => (pick j).2.2) idStates
  pure (aux_reset dops out.1 out.2.1 (some out.2.2))

/-- `linearReset.resolve`: `LinearReset.resolveCora`. -/
private def aux_linearResolve (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "resolve" req ["A", "B", "c", "outputs", "inputBinds"]
  let jA ← field req "A"
  let (q, N) := (← natField jA "rows", ← natField jA "cols")
  let A ← aux_mat dops q N "A" jA
  let binds := (← aux_binds req "inputBinds").flatten
  let S := binds.length
  let B ← aux_matOr0 dops q S "B" req
  let c ← aux_optVec dops q "c" req
  let outputs ← (← arrField req "outputs").toList.mapM fun C => do
    let ⟨p, M⟩ ← parseMatColsFixed dops.readExact N C
    pure (⟨p, M⟩ : Σ p, Mat 𝕋 p N)
  let G := aux_globals binds
  let out ← LinearReset.resolveCora A B outputs G fun s => binds.getD s.val (none, 0)
  pure (aux_reset dops out.1 out.2 c)

/-- `linearReset.nonlinearReset`: `LinearReset.nonlinearResetCora`. -/
private def aux_linearNonlinear (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "nonlinearReset" req ["A", "B", "c"]
  let jA ← field req "A"
  let (q, n) := (← natField jA "rows", ← natField jA "cols")
  let A ← aux_mat dops q n "A" jA
  let B ← aux_matOr0 dops q (aux_cols req "B") "B" req
  let c := (← aux_optVec dops q "c" req).getD fun _ => zero
  pure (aux_trees dops (.ok (LinearReset.nonlinearResetCora A B c)))


/-- `nonlinearReset.lift`: `NonlinearReset.liftCora`. -/
private def aux_nonlinearLift (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "lift" req ["program", "f", "N", "M", "stateBind", "inputBind", "identity"]
  let program ← exprProgram dops (← arrField req "program")
  let n := (← natArrField req "f").size
  let N ← natField req "N"
  let sb ← aux_index req "stateBind" n N
  let ⟨m, ib⟩ ← indexArrField req "inputBind" (← natField req "M")
  let f ← aux_exprs program req "f"
  let inputBind : Fin m → Nat := fun j => (ib j).val
  pure (aux_trees dops do NonlinearReset.liftCora (← f) N sb inputBind (aux_bool req "identity"))

/-- `nonlinearReset.synchronize`: `NonlinearReset.synchronizeCora`. -/
private def aux_nonlinearSynchronize (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "synchronize" req ["program", "resets", "q", "idStates"]
  let program ← exprProgram dops (← arrField req "program")
  let resets ← (← arrField req "resets").toList.mapM fun r =>
    aux_exprs program (Json.mkObj [("f", r)]) "f"
  let ids := (← natArrField req "idStates").toList
  pure (aux_trees dops do
    pure (NonlinearReset.synchronizeCora (← resets.mapM id) (← natField req "q") ids))

/-- `nonlinearReset.resolve`: `NonlinearReset.resolveCora`. -/
private def aux_nonlinearResolve (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "resolve" req ["program", "f", "n", "outputs", "inputBinds"]
  let program ← exprProgram dops (← arrField req "program")
  let f ← aux_exprs program req "f"
  let outputs ← (← arrField req "outputs").toList.mapM fun r =>
    aux_exprs program (Json.mkObj [("f", r)]) "f"
  let binds := (← aux_binds req "inputBinds").flatten
  let n ← natField req "n"
  pure (aux_trees dops do NonlinearReset.resolveCora (← f) n (← outputs.mapM id) binds)


/-- A transition of a component on `n` states. -/
private def aux_transition (dops : DtypeOps 𝕋) (n : Nat) (j : Json) :
    Except String (ParallelHybridAutomaton.TransitionCora 𝕋 n) := do
  let m := aux_cols j "B"
  pure { guard := ← parseHPolytopeFixed dops.readExact n (← field j "guard")
         m := m
         A := ← aux_mat dops n n "A" (← field j "A")
         B := ← aux_matOr0 dops n m "B" j
         c := ← aux_optVec dops n "c" j
         target := ← natField j "target"
         label := ((fieldOpt j "label").bind (·.getStr?.toOption)).getD "" }

/-- A component in its location. -/
private def aux_component (dops : DtypeOps 𝕋) (N : Nat) (binds : List (Option Nat × Nat))
    (j : Json) : Except String (ParallelHybridAutomaton.ComponentCora 𝕋 N) := do
  let n := (← natArrField j "stateBind").size
  let ⟨p, C⟩ ← match fieldOpt j "C" with
    | some C => parseMatColsFixed dops.readExact n C
    | none => pure ⟨n, fun i l => if i.val = l.val then one else zero⟩
  let m := aux_cols j "B"
  pure { n := n, stateBind := ← aux_index j "stateBind" n N, binds := binds, p := p, C := C,
         m := m, A := ← aux_mat dops n n "A" (← field j "A"), B := ← aux_matOr0 dops n m "B" j
         c := (← aux_optVec dops n "c" j).getD fun _ => zero
         locations := ((fieldOpt j "locations").bind (·.getNat?.toOption)).getD 1
         location := ((fieldOpt j "location").bind (·.getNat?.toOption)).getD 0
         labels := ((fieldOpt j "labels").bind (·.getArr?.toOption)).getD #[] |>.toList.filterMap
           (·.getStr?.toOption)
         trans := ← ((fieldOpt j "transitions").bind (·.getArr?.toOption)).getD #[]
           |>.toList.mapM (aux_transition dops n) }

/-- The components of the request. -/
private def aux_components (dops : DtypeOps 𝕋) (req : Json) :
    Except String (Σ N, List (ParallelHybridAutomaton.ComponentCora 𝕋 N)) := do
  let N ← natField req "N"
  let comps ← arrField req "components"
  let binds ← aux_binds (Json.mkObj [("b", Json.arr (← comps.mapM (field · "inputBinds")))]) "b"
  pure ⟨N, ← (comps.toList.zip binds).mapM fun (j, b) => aux_component dops N b j⟩

/-- `parallelHybridAutomaton.mergeFlows`: `ParallelHybridAutomaton.mergeFlowsLinearCora`. -/
private def aux_mergeFlows (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "mergeFlows" req ["N", "components"]
  let ⟨_, comps⟩ ← aux_components dops req
  let G := aux_globals (comps.flatMap (·.binds))
  let out := ParallelHybridAutomaton.mergeFlowsLinearCora G comps
  pure (aux_reset dops out.1 out.2.1 (some out.2.2))

/-- `parallelHybridAutomaton.mergeTransitionSets`: `mergeTransitionSetsCora`. -/
private def aux_mergeTransitionSets (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "mergeTransitionSets" req ["N", "components"]
  let ⟨_, comps⟩ ← aux_components dops req
  let joint ← ParallelHybridAutomaton.mergeTransitionSetsCora comps
  pure [("transitions", Json.arr (joint.toArray.map fun ⟨_, P, A, B, c, target⟩ =>
    Json.mkObj ([("guard", printHPolytope dops.showExact P)] ++ aux_reset dops A B (some c) ++
      [("target", Json.num target)])))]


/-- `parallelHybridAutomaton.build`: `ParallelHybridAutomaton.stateBinds` of the dimensions of
the components (`stateBinds_partition`). -/
private def aux_stateBinds (_ : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "build" req ["dims"]
  let dims := (← natArrField req "dims").toList
  pure [("stateBinds", Lean.toJson (ParallelHybridAutomaton.stateBinds dims))]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `op` of `linearReset.`, run; `none` for a name this file does not serve. -/
def handleLinearResetOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  let run := fun (h : DtypeOps 𝕋 → Json → Resp) => some (do
    aux_requireNearest dops ("linearReset." ++ op)
    h dops req)
  match op with
  | "lift" => run aux_linearLift
  | "synchronize" => run aux_linearSynchronize
  | "resolve" => run aux_linearResolve
  | "nonlinearReset" => run aux_linearNonlinear
  | _ => none

/-- `op` of `nonlinearReset.`, run; `none` for a name this file does not serve. -/
def handleNonlinearResetOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  let run := fun (h : DtypeOps 𝕋 → Json → Resp) => some (do
    aux_requireNearest dops ("nonlinearReset." ++ op)
    h dops req)
  match op with
  | "lift" => run aux_nonlinearLift
  | "synchronize" => run aux_nonlinearSynchronize
  | "resolve" => run aux_nonlinearResolve
  | _ => none

/-- `op` of `parallelHybridAutomaton.`, run; `none` for a name this file does not serve. -/
def handleParallelHybridAutomatonOp (dops : DtypeOps 𝕋) (op : String) (req : Json) :
    Option Resp :=
  let run := fun (h : DtypeOps 𝕋 → Json → Resp) => some (do
    aux_requireNearest dops ("parallelHybridAutomaton." ++ op)
    h dops req)
  match op with
  | "mergeFlows" => run aux_mergeFlows
  | "mergeTransitionSets" => run aux_mergeTransitionSets
  | "build" => run aux_stateBinds
  | _ => none

/-- The ops of `linearReset.`. -/
def linearResetOpNames : List String := [ "lift", "synchronize", "resolve", "nonlinearReset" ]

/-- The ops of `nonlinearReset.`. -/
def nonlinearResetOpNames : List String := [ "lift", "synchronize", "resolve" ]

/-- The ops of `parallelHybridAutomaton.`. -/
def parallelHybridAutomatonOpNames : List String := [ "build", "mergeFlows", "mergeTransitionSets" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
