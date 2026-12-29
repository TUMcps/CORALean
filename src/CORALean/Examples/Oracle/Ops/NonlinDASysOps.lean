import CORALean.ContDynamics.NonlinDASys.Operations.NewtonTestTrees
import CORALean.ContDynamics.NonlinDASys.Operations.LinErrorFloat
import CORALean.ContDynamics.NonlinDASys.Operations.CheckDecomposition
import CORALean.ContDynamics.NonlinDASys.Operations.AlgSet
import CORALean.ContDynamics.NonlinDASys.Operations.ReachLoopFloat
import CORALean.ContDynamics.NonlinearSys.Operations.DynModelFloat
import CORALean.Examples.Oracle.Ops.NonlinearSysOps
import CORALean.Global.Float.NoNaN
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.WireScalars
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# The differential-algebraic ops: CORA.cpp's `nonlinDASys` steps

`linError` is `NonlinDASys.linErrorFloat`, the error of CORA.cpp's DAE step
(`priv_dae_lin_error`) in its order, at `nearest` only: the request holds the linearization, the
sets `R`, `Vy` and `U0`, the `decomposition` and, per call of `hessian_enclosure`, the
`hessians`; the reply is the error and the boxes the derivatives were asked for (the oracle's
README). `reach` is `NonlinDASys.reachLoopFloat` (`dynModelFloat_reachLoopFloat_outer`) and
`checkDecomposition` is `NonlinDASys.DecompositionIn.ownsAll`, both at every dtype.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       16-December-2026
-- Last update:   23-December-2026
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


/-- The decomposition of a request, `{vGen, subsystems}`. -/
private def aux_decomposition (dops : DtypeOps 𝕋) (n p m : Nat) (j : Json) :
    Except String (NonlinDASys.DecompositionIn 𝕋 n p m) := do
  let ⟨nv, vGen⟩ ← parseVecDyn dops.readExact (← field j "vGen")
  let subs ← (← arrField j "subsystems").toList.mapM (aux_subsystem dops n p m nv)
  pure ⟨nv, vGen, subs⟩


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
    | some j => do pure (some (← aux_decomposition dops n p m j))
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

/-- The point and the matrices of a step, `{xStar, yStar, M, N, S}`. -/
private def aux_point (dops : DtypeOps 𝕋) (n p : Nat) (j : Json) :
    Except String (NonlinDASys.LoopPoint 𝕋 n p) := do
  checkFields "reach" j ["xStar", "yStar", "M", "N", "S"]
  pure { xs := ← parseVecFixed dops.readExact n (← field j "xStar")
         ys := ← parseVecFixed dops.readExact p (← field j "yStar")
         M := ← aux_mat dops n p "M" j
         N := ← aux_mat dops p p "N" j
         S := ← aux_mat dops p n "S" j }

/-- The relation at the start: `relation`, `{xStar, yStar, S, lo, hi}`, or the box `Y0`. -/
private def aux_relation (dops : DtypeOps 𝕋) (n p : Nat) (req : Json) :
    Except String (NonlinDASys.AlgRelation 𝕋 n p) := do
  match fieldOpt req "relation", fieldOpt req "Y0" with
  | some j, none =>
    checkFields "reach" j ["xStar", "yStar", "S", "lo", "hi"]
    pure { xs := ← parseVecFixed dops.readExact n (← field j "xStar")
           ys := ← parseVecFixed dops.readExact p (← field j "yStar")
           S := ← aux_mat dops p n "S" j
           W := ⟨← parseVecFixed dops.readExact p (← field j "lo"),
             ← parseVecFixed dops.readExact p (← field j "hi")⟩ }
  | none, some j =>
    pure { xs := fun _ => zero, ys := fun _ => zero, S := fun _ _ => zero,
           W := ⟨← parseVecFixed dops.readExact p (← field j "lo"),
             ← parseVecFixed dops.readExact p (← field j "hi")⟩ }
  | _, _ => throw "reach: give one of `Y0` and `relation`"

/-- A vector of the request, zero when absent. -/
private def aux_vecOr (dops : DtypeOps 𝕋) (k : Nat) (req : Json) (name : String) :
    Except String (Vec 𝕋 k) :=
  match fieldOpt req name with
  | some j => parseVecFixed dops.readExact k j
  | none => pure fun _ => zero

/-- `nonlinDASys.reach`: `NonlinDASys.reachLoopFloat` on the trees of the request. -/
def handleNonlinDASysReach (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reach" req ["n", "p", "m", "f", "g", "tuning", "X0", "Y0", "relation", "U",
    "timeStep", "taylorTerms", "zonotopeOrder", "points", "abstrerrX", "abstrerrY", "enlarge",
    "floor", "fuel"]
  -- the system: `f` and `g` over the stacked state `(x, y)`
  let n ← natField req "n"
  let p ← natField req "p"
  let m ← natField req "m"
  let fs ← (← arrField req "f").mapM (parseDynExpr dops (n + p) m)
  let gs ← (← arrField req "g").mapM (parseDynExpr dops (n + p) m)
  if hf : fs.size = n then
  if hg : gs.size = p then
    let f : Fin n → DynExpr 𝕋 := fun i => fs[i.val]'(hf ▸ i.isLt)
    let g : Fin p → DynExpr 𝕋 := fun i => gs[i.val]'(hg ▸ i.isLt)
    let fm := NonlinearSys.dynModelFloat (← natField req "tuning") (n + p) m (Fin.append f g)
    -- the sets, the options and the guesses
    let U ← match fieldOpt req "U" with
      | some j => parseZonotopeFixed dops.readExact m j
      | none => pure (Zonotope.origin m)
    let options : LinearSys.ReachFloatOptions 𝕋 := {
      Δt := ← dops.readExact "timeStep" (← scalarField req "timeStep")
      η := ← natField req "taylorTerms"
      ρ := ← natField req "zonotopeOrder" }
    let scalarOr := fun (name : String) (a e : Int) => match fieldOpt req name with
      | some _ => do dops.readExact name (← scalarField req name)
      | none => dops.readExact name (.dy ⟨a, e⟩)
    let points ← (← arrField req "points").toList.mapM (aux_point dops n p)
    -- the steps: 1.1 as a double, and the floor 2^-40
    match NonlinDASys.reachLoopFloat fm U options (← scalarOr "enlarge" 2476979795053773 (-51))
        (← scalarOr "floor" 1 (-40)) (← match fieldOpt req "fuel" with
          | some _ => natField req "fuel"
          | none => pure 100) points
        (← parseZonotopeFixed dops.readExact n (← field req "X0")) (← aux_relation dops n p req)
        (← aux_vecOr dops n req "abstrerrX") (← aux_vecOr dops p req "abstrerrY") with
    | none => throw "reach: a step failed: a box left the domain, or a guess was never confirmed"
    | some Ss =>
      if !noNaN (𝕋 := 𝕋) (Ss.map fun S => (S.Rti, S.Rtp, S.rel.W.inf, S.rel.W.sup)) then
        throw "a float of the result is NaN (an overflow in the run)"
      pure [("steps", Json.arr (Ss.toArray.map fun S => Json.mkObj [
        ("timeInterval", printZonotope dops.showExact S.Rti),
        ("timePoint", printZonotope dops.showExact S.Rtp),
        ("algebraicInterval", printZonotope dops.showExact (S.rel.algSet S.Rti)),
        ("algebraicPoint", printZonotope dops.showExact (S.rel.algSet S.Rtp)),
        ("lo", printVec dops.showExact S.rel.W.inf), ("hi", printVec dops.showExact S.rel.W.sup),
        ("abstrerrX", printVec dops.showExact S.errX),
        ("abstrerrY", printVec dops.showExact S.errY)]))]
  else throw s!"`g` has {gs.size} components, expected p = {p}"
  else throw s!"`f` has {fs.size} components, expected n = {n}"

/-- `nonlinDASys.newtonTest`: `NonlinDASys.newtonTestTrees` of the stacked trees `(f, g)` over the
stacked variables: `value = true` proves exactly one steady state within `r` of `z`. -/
def handleNonlinDASysNewtonTest (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "newtonTest" req ["n", "p", "m", "f", "g", "tuning", "u", "z", "r", "inverse"]
  let k := (← natField req "n") + (← natField req "p")
  let m ← natField req "m"
  let fs ← (← arrField req "f").mapM (parseDynExpr dops k m)
  let gs ← (← arrField req "g").mapM (parseDynExpr dops k m)
  let hs := fs ++ gs
  if h : hs.size = k then
    let f : Fin k → DynExpr 𝕋 := fun i => hs[i.val]'(lt_of_lt_of_eq i.isLt h.symm)
    -- the inverse of the Jacobian that the caller found, trusted for nothing
    let hint ← (fieldOpt req "inverse").mapM fun _ => do
      let rows ← readFloatRows dops req "inverse" k
      pure (fun i j => (rows.getD i #[]).getD j FloatOps.zero : Mat 𝕋 k k)
    pure [("value", Json.bool (NonlinDASys.newtonTestTrees (← natField req "tuning") f
      (← parseVecFixed dops.readExact m (← field req "u"))
      (← parseVecFixed dops.readExact k (← field req "z"))
      (← dops.readExact "r" (← scalarField req "r")) hint))]
  else throw s!"newtonTest: `f` and `g` have {hs.size} components, expected {k}"

/-- `nonlinDASys.checkDecomposition`: whether the decomposition owns every state and every
algebraic variable (`NonlinDASys.DecompositionIn.ownsAll_owns`); wrong shapes are an error. -/
def handleNonlinDASysCheckDecomposition (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "checkDecomposition" req ["n", "p", "m", "decomposition"]
  let d ← aux_decomposition dops (← natField req "n") (← natField req "p") (← natField req "m")
    (← field req "decomposition")
  pure [("accepted", Json.bool d.ownsAll)]

/-- Every op of this file, without the `nonlinDASys.` prefix. -/
def nonlinDASysOpNames : List String := [ "checkDecomposition", "linError", "newtonTest", "reach" ]

/-- `op` of `nonlinDASys.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleNonlinDASysOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "checkDecomposition" => some (handleNonlinDASysCheckDecomposition dops req)
  | "linError" => some (handleNonlinDASysLinError dops req)
  | "newtonTest" => some (handleNonlinDASysNewtonTest dops req)
  | "reach" => some (handleNonlinDASysReach dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
