import CORALean.ContDynamics.NonlinDASys.Operations.LinErrorFloat
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# The differential-algebraic ops: CORA.cpp's `nonlinDASys` steps

`linError` is `NonlinDASys.linErrorFloat`, the linearization error of CORA.cpp's DAE step
(`priv_dae_lin_error`) in its order. The request holds the linearization (`xStar`, `yStar`,
`uStar`, `gStar` columns; `D`, `E`, `Finv`, `CFinv`), the sets `R`, `Vy` and `U0` (none without
inputs), `decomposition` (`vGen`, `subsystems` of `{X, Y, Uv, Uy, Uu}`; none for the whole
system), `errorOrder`, `zonotopeOrder`, and `hessians`: per call of `hessian_enclosure` in order,
`f` and `g`, an entry `null` (zero) or `[lo, hi]`. The reply is the error and the boxes the
derivatives were asked for (`boxes`, `{x, y, u}` of `{lo, hi}`). At `nearest` only.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An `r × c` matrix. -/
private def aux_mat (dops : DtypeOps 𝕋) (r c : Nat) (name : String) (j : Json) :
    Except String (Mat 𝕋 r c) := do
  let ⟨r', M⟩ ← parseMatColsFixed dops.readExact c (← field j name)
  if h : r' = r then pure (h ▸ M) else throw s!"`{name}` has {r'} rows, expected {r}"

/-- A matrix with `c` columns, its rows read off the request. -/
private def aux_rowsOf (dops : DtypeOps 𝕋) (c : Nat) (name : String) (j : Json) :
    Except String ((r : Nat) × Mat 𝕋 r c) :=
  do parseMatColsFixed dops.readExact c (← field j name)

/-- The second derivatives of one call: per entry none or its bounds. -/
private def aux_entries (dops : DtypeOps 𝕋) (j : Json) :
    Except String (Array (Option (𝕋 × 𝕋))) := do
  let read := fun (x : Json) => do dops.readExact "H" (← scalarField (Json.mkObj [("H", x)]) "H")
  (← j.getArr?).mapM fun e => match e with
    | Json.null => pure none
    | _ => do
      let b ← e.getArr?
      if b.size ≠ 2 then throw "an entry of `hessians` is not `[lo, hi]`"
      pure (some (← read b[0]!, ← read b[1]!))

/-- A subsystem `{X, Y, Uv, Uy, Uu}` of a system of `n` states, `p` algebraic variables, `m`
inputs, and `nv` voltages. -/
private def aux_subsystem (dops : DtypeOps 𝕋) (n p m nv : Nat) (j : Json) :
    Except String (NonlinDASys.SubsystemIn 𝕋 n p m nv) := do
  let ⟨ni, X⟩ ← aux_rowsOf dops n "X" j
  let ⟨pi, Y⟩ ← aux_rowsOf dops p "Y" j
  let ⟨mi, Uv⟩ ← aux_rowsOf dops nv "Uv" j
  pure ⟨ni, pi, mi, X, Y, Uv, ← aux_mat dops mi p "Uy" j, ← aux_mat dops mi m "Uu" j⟩

/-- A list of values as a column. -/
private def aux_column (dops : DtypeOps 𝕋) (l : List 𝕋) : Json :=
  printVec dops.showExact fun i : Fin l.length => l.get i

/-- A box `{x, y, u}` of `{lo, hi}`. -/
private def aux_box (dops : DtypeOps 𝕋) (b : NonlinDASys.LinErrorBox 𝕋) : Json :=
  let range := fun (r : List 𝕋 × List 𝕋) =>
    Json.mkObj [("lo", aux_column dops r.1), ("hi", aux_column dops r.2)]
  Json.mkObj [("x", range b.x), ("y", range b.y), ("u", range b.u)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `nonlinDASys.linError`: `NonlinDASys.linErrorFloat` of the request. -/
def handleNonlinDASysLinError (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  dops.requireUnguaranteed "nonlinDASys.linError"
  checkFields "linError" req ["xStar", "yStar", "uStar", "gStar", "D", "E", "Finv", "CFinv", "R",
    "Vy", "U0", "decomposition", "errorOrder", "zonotopeOrder", "hessians"]
  -- the sizes and the linearization
  let ⟨n, xStar⟩ ← parseVecDyn dops.readExact (← field req "xStar")
  let ⟨p, yStar⟩ ← parseVecDyn dops.readExact (← field req "yStar")
  let ⟨m, uStar⟩ ← parseVecDyn dops.readExact (← field req "uStar")
  let L : NonlinDASys.LinErrorPointIn 𝕋 n p m := {
    xStar := xStar, yStar := yStar, uStar := uStar
    gStar := ← parseVecFixed dops.readExact p (← field req "gStar")
    D := ← aux_mat dops p n "D" req
    E := ← aux_mat dops p m "E" req
    Finv := ← aux_mat dops p p "Finv" req
    CFinv := ← aux_mat dops n p "CFinv" req }
  -- the sets, the decomposition and the derivatives
  let U0 ← match fieldOpt req "U0" with
    | none => pure none
    | some j => do pure (some (← parseZonotopeFixed dops.readExact m j))
  let dec ← match fieldOpt req "decomposition" with
    | none => pure none
    | some j => do
      let ⟨nv, vGen⟩ ← parseVecDyn dops.readExact (← field j "vGen")
      let subs ← (← arrField j "subsystems").toList.mapM (aux_subsystem dops n p m nv)
      pure (some ⟨nv, vGen, subs⟩)
  -- the second derivatives at the boxes, in the order they were asked for
  let hessians ← (← arrField req "hessians").toList.mapM fun j => do
    pure (⟨← aux_entries dops (← field j "f"), ← aux_entries dops (← field j "g")⟩ :
      NonlinDASys.HessianIn 𝕋)
  -- the error
  match NonlinDASys.linErrorFloat L (← parseZonotopeFixed dops.readExact n (← field req "R"))
      (← parseZonotopeFixed dops.readExact p (← field req "Vy")) U0 dec
      (← natField req "errorOrder") (← natField req "zonotopeOrder") hessians with
  | none => throw "linError: fewer second derivatives than the boxes they are asked for"
  | some e => pure [("set", printZonotope dops.showExact e.set),
      ("bound", printVec dops.showExact e.bound), ("boundX", printVec dops.showExact e.boundX),
      ("boundY", printVec dops.showExact e.boundY),
      ("algebraic", printZonotope dops.showExact e.algebraic),
      ("boxes", Json.arr (e.boxes.toArray.map (aux_box dops)))]

/-- Every op of this file, without the `nonlinDASys.` prefix. -/
def nonlinDASysOpNames : List String := [ "linError" ]

/-- `op` of `nonlinDASys.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleNonlinDASysOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "linError" => some (handleNonlinDASysLinError dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
