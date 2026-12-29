import CORALean.ContDynamics.NonlinearSysDT.Operations.SimulateDynExpr
import CORALean.HybridDynamics.Operations.NonlinearResetJacobianFloat
import CORALean.Examples.Oracle.Ops.NonlinearSysOps

/-!
# The systems whose fields are functions, as constructed

`<class>.build` of a system that CORA.cpp builds from functions: the functions as trees, `n` states
(for a window or an algebraic system all the variables that are states), `m` inputs and one point
`x`, `u`, a neural-network controlled system also its sampling period `dt`, a level set the
comparison operators `ops`. The reply holds the sizes and the values of the trees at the point
(`NonlinearSysDT.simulateDynExpr`), `y` for `f` and `z` for `g`. `nonlinearReset.jacobian` replies
with `NonlinearReset.jacobianFloat` at the point (`NonlinearReset.jacobianFloat_mem`), `J` row by
row, the states before the inputs.

## Inputs
* `dops` – dtype operations
* `cls` – class of the operation
* `name` – name of the operation after the dot, `build`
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

/-- The values of the trees of the field `name` at the point. -/
private def aux_values (dops : DtypeOps 𝕋) (n m : Nat) (req : Json) (name : String)
    (x : Vec 𝕋 n) (u : Vec 𝕋 m) : Except String (List (String × Json)) := do
  let trees ← (← arrField req name).mapM (parseDynExpr dops n m)
  -- the trees as the output equation of a system that stays at the point
  match NonlinearSysDT.simulateDynExpr 20 (fun i : Fin n => DynExpr.x i)
      (fun i : Fin trees.size => trees.getD i .zero) x (fun _ => u) 1 with
  | some (p :: _) => pure [(if name = "f" then "y" else "z", printIntervalVec dops.showExact p.2)]
  | _ => throw s!"build: a tree of `{name}` is not certified smooth at the point"

/-- The sizes and the values of the trees of `f`, and of `g` if given, at the point. -/
private def aux_build (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "build" req ["n", "m", "f", "g", "x", "u", "dt", "ops"]
  let (n, m) := (← natField req "n", ← natField req "m")
  let x ← parseVecFixed dops.readExact n (← field req "x")
  let u ← parseVecFixed dops.readExact m (← field req "u")
  let y ← aux_values dops n m req "f" x u
  let z ← if (fieldOpt req "g").isSome then aux_values dops n m req "g" x u else pure []
  -- the stored data beside the functions, as given
  let stored := ["dt", "ops"].filterMap fun k => (fieldOpt req k).map (k, ·)
  pure ([("n", Lean.toJson n), ("m", Lean.toJson m)] ++ y ++ z ++ stored)

/-- The Jacobian of the trees of `f` at the point, row by row. -/
private def aux_jacobian (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "jacobian" req ["n", "m", "f", "x", "u"]
  let (n, m) := (← natField req "n", ← natField req "m")
  let x ← parseVecFixed dops.readExact n (← field req "x")
  let u ← parseVecFixed dops.readExact m (← field req "u")
  let trees ← (← arrField req "f").mapM (parseDynExpr dops n m)
  let J := NonlinearReset.jacobianFloat 20 (fun i : Fin trees.size => trees.getD i .zero)
    (Interval.point x) (Interval.point u)
  let box := fun k : Fin (trees.size * (n + m)) => J k.divNat k.modNat
  pure [("J", printIntervalVec dops.showExact ⟨fun k => (box k).inf 0, fun k => (box k).sup 0⟩)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `<class>.build`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleSystemBuildOp (dops : DtypeOps 𝕋) (cls name : String) (req : Json) : Option Resp :=
  match cls, name with
  | "nonlinearSysDT", "build" => some (aux_build dops req)
  | "nonlinearARX", "build" => some (aux_build dops req)
  | "nonlinDASys", "build" => some (aux_build dops req)
  | "nonlinParamSys", "build" => some (aux_build dops req)
  | "nonlinearReset", "build" => some (aux_build dops req)
  | "nonlinearReset", "jacobian" => some (aux_jacobian dops req)
  | "neurNetContrSys", "build" => some (aux_build dops req)
  | "levelSet", "build" => some (aux_build dops req)
  | _, _ => none

/-- Every op of this file, with its class. -/
def systemBuildOpNames : List String :=
  [ "levelSet.build", "neurNetContrSys.build", "nonlinDASys.build", "nonlinParamSys.build",
    "nonlinearARX.build", "nonlinearReset.build", "nonlinearReset.jacobian",
    "nonlinearSysDT.build" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
