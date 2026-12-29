import CORALean.ContDynamics.LinearSys.Operations.IsequalFloat
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.Examples.Oracle.Ops.WireScalars
import CORALean.HybridDynamics.Operations.StoredParallelIsequalFloat

/-!
# `isequal` of linear systems, linear resets, transitions, locations and hybrid automata

`x` and `y` hold the stored matrices of two objects by name, offsets as columns; an absent one is
left out. Before the comparison (`LinearSys.isequalFloat`) absent fields of a system are filled as
CORA.cpp fills them: an absent `C` is the identity of the size of `A`, an absent offset `c` or `k`
is zero where the other object has one; an absent offset of a reset is zero. A transition is
`{"guard", "reset", "target", "label"}`, a location `{"invariant", "flow", "c", "transitions"}`, an
automaton a list of locations, a parallel one a list of automata; `true` is proved
(`StoredLocation.isequalFloat_exact`).

## Inputs
* `dops` – dtype operations
* `cls` – class of the objects
* `name` – name of the operation after the dot, `isequal`
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Sonnet 5.6, Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The matrix of the field `name`, if the object has one. -/
private def aux_field (dops : DtypeOps 𝕋) (j : Json) (name : String) :
    Except String (Option (Σ r c : ℕ, Fin r → Fin c → 𝕋)) :=
  match fieldOpt j name with
  | none => pure none
  | some v => do
    let d ← parseMatDyn dops.readExact v
    pure (some ⟨d.r, d.c, d.M⟩)

/-- The fields of a system as CORA.cpp compares them, `other` the other system. -/
private def aux_system (dops : DtypeOps 𝕋) (j other : Json) :
    Except String (List (Option (Σ r c : ℕ, Fin r → Fin c → 𝕋))) := do
  let A ← aux_field dops j "A"
  -- the output matrix, the identity without one
  let C := match ← aux_field dops j "C" with
    | some C => some C
    | none => A.map fun a => ⟨a.1, a.1, fun i k => if i = k then FloatOps.one else FloatOps.zero⟩
  -- an offset that only the other object has is zero here
  let offset := fun name => do
    match ← aux_field dops j name with
    | some v => pure (some v)
    | none =>
      pure ((← aux_field dops other name).map fun w =>
        (⟨w.1, w.2.1, fun _ _ => FloatOps.zero⟩ : Σ r c : ℕ, Fin r → Fin c → 𝕋))
  pure [A, ← aux_field dops j "B", ← aux_field dops j "E", C, ← aux_field dops j "D",
    ← aux_field dops j "F", ← offset "c", ← offset "k"]

/-- The fields of a reset, an absent offset as zeros of the post-state. -/
private def aux_reset (dops : DtypeOps 𝕋) (j : Json) :
    Except String (List (Option (Σ r c : ℕ, Fin r → Fin c → 𝕋))) := do
  let A ← aux_field dops j "A"
  let c := match ← aux_field dops j "c" with
    | some c => some c
    | none => A.map fun a => ⟨a.1, 1, fun _ _ => FloatOps.zero⟩
  pure [A, ← aux_field dops j "B", c]

/-- A transition: an affine reset and a guard by its rows. -/
private def aux_transition (dops : DtypeOps 𝕋) (j : Json) :
    Except String (StoredTransition 𝕋) := do
  pure { guard := ← readFiniteRows dops j "guard", reset := ← aux_reset dops (← field j "reset"),
         target := ← (← arrField j "target").toList.mapM fun t => t.getNat?,
         label := ← strField j "label" }

/-- A location; the absent matrices of its flow are filled against those of `other`. -/
private def aux_location (dops : DtypeOps 𝕋) (j other : Json) :
    Except String (StoredLocation 𝕋) := do
  let flow ← aux_system dops (← field j "flow") (← field other "flow")
  pure { invariant := ← readFiniteRows dops j "invariant", flow := flow ++ [← aux_field dops j "c"],
         transitions := ← (← arrField j "transitions").toList.mapM (aux_transition dops) }

/-- The locations of two automata, each against the one at its place in the other. -/
private def aux_locations (dops : DtypeOps 𝕋) (a b : Array Json) :
    Except String (List (StoredLocation 𝕋)) :=
  (List.range a.size).mapM fun k =>
    let j := a.getD k Json.null
    aux_location dops j (b.getD k j)

/-- The components of two parallel automata, the same way. -/
private def aux_components (dops : DtypeOps 𝕋) (a b : Array Json) :
    Except String (List (List (StoredLocation 𝕋))) :=
  (List.range a.size).mapM fun k => do
    let A ← (a.getD k Json.null).getArr?
    aux_locations dops A ((b.getD k (Json.arr A)).getArr?.toOption.getD A)

/-- The bindings of the inputs: per component, pairs of numbers (`0` for a global input, else the
component from 1, and the index). -/
private def aux_binds (req : Json) (name : String) : Except String (List (List (ℕ × ℕ))) := do
  (← arrField req name).toList.mapM fun c => do
    (← c.getArr?).toList.mapM fun p => do
      pure (← (← p.getArrVal? 0).getNat?, ← (← p.getArrVal? 1).getNat?)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `<class>.isequal`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleIsequalOp (dops : DtypeOps 𝕋) (cls name : String) (req : Json) : Option Resp :=
  match cls, name with
  | "linearSys", "isequal" => some (do
      checkFields name req ["x", "y", "tol"]
      let (x, y) := (← field req "x", ← field req "y")
      let tol ← dops.readExact "tol" (← scalarField req "tol")
      valueBool (LinearSys.isequalFloat tol (← aux_system dops x y) (← aux_system dops y x)))
  | "linearReset", "isequal" => some (do
      checkFields name req ["x", "y", "tol"]
      let tol ← dops.readExact "tol" (← scalarField req "tol")
      valueBool (LinearSys.isequalFloat tol (← aux_reset dops (← field req "x"))
        (← aux_reset dops (← field req "y"))))
  -- the parts of a hybrid automaton
  | "transition", "isequal" => some (do
      checkFields name req ["x", "y", "tol"]
      let tol ← dops.readExact "tol" (← scalarField req "tol")
      valueBool ((← aux_transition dops (← field req "x")).isequalFloat tol
        (← aux_transition dops (← field req "y"))))
  | "location", "isequal" => some (do
      checkFields name req ["x", "y", "tol"]
      let (x, y) := (← field req "x", ← field req "y")
      let tol ← dops.readExact "tol" (← scalarField req "tol")
      valueBool ((← aux_location dops x y).isequalFloat tol (← aux_location dops y x)))
  -- whole automata
  | "hybridAutomaton", "isequal" => some (do
      checkFields name req ["x", "y", "tol"]
      let (x, y) := (← arrField req "x", ← arrField req "y")
      let tol ← dops.readExact "tol" (← scalarField req "tol")
      valueBool (StoredLocation.isequalListFloat tol (← aux_locations dops x y)
        (← aux_locations dops y x)))
  | "parallelHybridAutomaton", "isequal" => some (do
      checkFields name req ["x", "y", "bindsX", "bindsY", "tol"]
      let (x, y) := (← arrField req "x", ← arrField req "y")
      let tol ← dops.readExact "tol" (← scalarField req "tol")
      valueBool (StoredLocation.isequalParallelFloat tol
        (← aux_binds req "bindsX", ← aux_binds req "bindsY") (← aux_components dops x y)
        (← aux_components dops y x)))
  | _, _ => none

/-- Every op of this file, with its class. -/
def isequalOpNames : List String :=
  [ "hybridAutomaton.isequal", "linearReset.isequal", "linearSys.isequal", "location.isequal",
    "parallelHybridAutomaton.isequal", "transition.isequal" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
