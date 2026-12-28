import CORALean.ContDynamics.LinearSys.Operations.IsequalFloat
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# `isequal` of linear systems and of linear resets

`x` and `y` hold the stored matrices of two objects by name, offsets as columns; an absent one is
left out. Before the comparison (`LinearSys.isequalFloat`) absent fields of a system are filled as
CORA.cpp fills them: an absent `C` is the identity of the size of `A`, an absent offset `c` or `k`
is zero where the other object has one; an absent offset of a reset is zero.

## Inputs
* `dops` – dtype operations
* `cls` – class of the objects
* `name` – name of the operation after the dot, `isequal`
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Sonnet 5.6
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
  | _, _ => none

/-- Every op of this file, with its class. -/
def isequalOpNames : List String := [ "linearReset.isequal", "linearSys.isequal" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
