import CORALean.ContDynamics.NonlinearARX.Operations.ReachFloat
import CORALean.ContDynamics.NonlinearSysDT.Operations.ReachPolyFloat
import CORALean.Examples.Oracle.Ops.LinearSysDTOps
import CORALean.Examples.Oracle.Ops.NonlinearSysOps
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.PolyZonotopeCodec
import CORALean.Examples.Oracle.Ops.PolyZonotopeHash
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.Global.Float.NoNaN

/-!
# The reachable sets of nonlinear discrete-time and ARX systems

`nonlinearSysDT.reach`, `nonlinearSysDT.reachPoly` and `nonlinearARX.reach`, at every dtype and in
the order of CORA.cpp, whose numbers they are at `nearest`. Every set holds the states or outputs of
every run at its time point (`NonlinearSysDT.reachFloat_outer`, `reachPolyFloat_outer`,
`NonlinearARX.reachFloat_outer`), for the model of the trees (`dynModelThirdFloat_encloses`), which
is refused where a tree is not smooth on a box of the run. Fields: the README.

## Inputs
* `dops` – dtype operations
* `cls` – class of the op
* `op` – op name inside the class
* `req` – request

## Output
* the response fields or an error message; `none` for a name this file does not serve
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The order of the series, the tensor order and the two zonotope orders. -/
private def aux_orders (req : Json) : Except String (Nat × Nat × Nat × Nat) := do
  let κ ← natField req "tensorOrder"
  if κ ≠ 2 && κ ≠ 3 then throw "`tensorOrder` must be 2 or 3"
  pure (← natOrDefault req "k" 20, κ, ← natField req "errorOrder", ← natField req "zonotopeOrder")

/-- The message for a step without a result. -/
private def aux_domMsg : String :=
  "the run left the domain of the dynamics: a tree or one of its derivatives is not certified \
    smooth on the box of a step"

/-- The input set, `0` if the request has none. -/
private def aux_inputSet (dops : DtypeOps 𝕋) (req : Json) (m : Nat) :
    Except String (Zonotope (Vec 𝕋 m)) :=
  match fieldOpt req "U" with
  | some j => parseZonotopeFixed dops.readExact m j
  | none => pure (Zonotope.point fun _ => FloatOps.zero)

/-- The third-order model of the request's trees. -/
private def aux_model (dops : DtypeOps 𝕋) (req : Json) (ps : Nat) :
    Except String (Σ n m : Nat, NonlinearSys.FloatThirdModel 𝕋 n m) := do
  let (n, m) := (← natField req "n", ← natField req "m")
  let fs ← (← arrField req "f").mapM (parseDynExpr dops n m)
  if fs.size ≠ n then throw s!"`f` has {fs.size} trees, expected {n}"
  pure ⟨n, m, NonlinearSys.dynModelThirdFloat ps n m fun i => fs.getD i .zero⟩

/-- `nonlinearSysDT.reach`: `NonlinearSysDT.reachFloat`, the states after each of `steps` steps and
the errors that were added. -/
private def aux_reach (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reach" req ["n", "m", "f", "k", "X0", "U", "steps", "tensorOrder", "errorOrder",
    "zonotopeOrder"]
  let (ps, κ, oe, ρ) ← aux_orders req
  let ⟨n, m, fm⟩ ← aux_model dops req ps
  let U ← aux_inputSet dops req m
  let X₀ ← parseZonotopeFixed dops.readExact n (← field req "X0")
  match NonlinearSysDT.reachFloat fm κ oe ρ (fun _ => U) (← natField req "steps") 0 X₀ with
  | none => throw s!"reach: {aux_domMsg}"
  | some L =>
    if !noNaN (𝕋 := 𝕋) (L.map (·.1)) then throw nanMsg
    pure [("R", Json.arr (L.toArray.map fun S => printZonotope dops.showExact S.1)),
      ("error", Json.arr (L.toArray.map fun S => printZonotope dops.showExact S.2))]

/-- `nonlinearSysDT.reachPoly`: `NonlinearSysDT.reachPolyFloat` from a polynomial zonotope, whose
identifiers the sets keep as far as they read them. -/
private def aux_reachPoly (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reachPoly" req ["n", "m", "f", "k", "X0", "U", "steps", "tensorOrder", "errorOrder",
    "zonotopeOrder"]
  let (ps, κ, oe, ρ) ← aux_orders req
  let ⟨n, m, fm⟩ ← aux_model dops req ps
  let U ← aux_inputSet dops req m
  let X₀ ← parsePolyZonotopeFixed dops.readExact n (← field req "X0")
  let ids ← parsePolyZonotopeIds X₀ (← field req "X0")
  match NonlinearSysDT.reachPolyFloat fm κ oe ρ (hashedColumnOrder #[]) (fun _ => U)
      (← natField req "steps") 0 X₀ with
  | none => throw s!"reachPoly: {aux_domMsg}"
  | some L =>
    -- the identifiers of the factors still read, step by step
    let (Rs, _) := L.foldl (fun (acc : Array Json × (Σ _P : PolyZonotope (Vec 𝕋 n), Array Nat)) S =>
      let left := usedPolyZonotopeIds acc.2.1 S.1.2 acc.2.2
      (acc.1.push (printPolyZonotopeIds dops.showExact S.1.1 left), ⟨S.1.1, left⟩))
      (#[], ⟨X₀, ids⟩)
    pure [("R", Json.arr Rs),
      ("error", Json.arr (L.toArray.map fun S => printZonotope dops.showExact S.2))]

/-- `nonlinearARX.reach`: `NonlinearARX.reachFloat`, the output sets of the time points `0` to
`K - 1`, with the input `u(k)` in the set `u[k] ⊕ U`. -/
private def aux_reachARX (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reach" req ["p", "m", "f", "k", "Y0", "U", "u", "K", "tensorOrder", "errorOrder",
    "zonotopeOrder"]
  let (ps, κ, oe, ρ) ← aux_orders req
  let (p, m, K) := (← natField req "p", ← natField req "m", ← natField req "K")
  if p = 0 then throw "`p` must be positive"
  let q := (← arrField req "f").size
  let fs ← (← arrField req "f").mapM (parseDynExpr dops (p * q) ((p + 1) * m))
  let Y₀ ← parseZonotopeFixed dops.readExact (p * q) (← field req "Y0")
  -- the input set of each time point: the set moved by the row of the signal
  let U ← aux_inputSet dops req m
  let Us ← match fieldOpt req "u" with
    | none => pure (Array.replicate (max p K) U)
    | some j => do
      let ⟨r, M⟩ ← parseMatColsFixed dops.readExact m j
      if r < max p K then throw "`u` needs a row per time point"
      pure ((List.finRange r).toArray.map fun k => (U ⊞ Zonotope.point (M k)).materialise)
  match NonlinearARX.reachFloat ps κ oe ρ (fun i : Fin q => fs.getD i .zero) Y₀
      (fun k => Us.getD k U) K with
  | none => throw s!"reach: {aux_domMsg}"
  | some L =>
    if !noNaN (𝕋 := 𝕋) L then throw nanMsg
    pure [("Y", Json.arr (L.toArray.map (printZonotope dops.showExact)))]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `op` of the class `cls`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleNonlinearReachDTOp (dops : DtypeOps 𝕋) (cls op : String) (req : Json) : Option Resp :=
  match cls, op with
  | "nonlinearSysDT", "reach" => some (aux_reach dops req)
  | "nonlinearSysDT", "reachPoly" => some (aux_reachPoly dops req)
  | "nonlinearSysDT", "observeStripBased" => some (handleNonlinearSysDTObserve dops req)
  | "nonlinearARX", "reach" => some (aux_reachARX dops req)
  | _, _ => none

/-- Every op of this file. -/
def nonlinearReachDTOpNames : List String :=
  ["nonlinearSysDT.reach", "nonlinearSysDT.reachPoly", "nonlinearARX.reach",
    "nonlinearSysDT.observeStripBased"]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
