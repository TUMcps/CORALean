import CORALean.ContDynamics.LinearSysDT.Operations.CanonicalFloat
import CORALean.ContDynamics.LinearSysDT.Operations.ObserveDataCoraFloat
import CORALean.ContDynamics.LinearSysDT.Operations.ObserveIntervalCoraFloat
import CORALean.ContDynamics.LinearSysDT.Operations.ObservePropagationCoraFloat
import CORALean.ContDynamics.LinearSysDT.Operations.ObserveStripBasedCoraFloat
import CORALean.ContDynamics.LinearSysDT.Operations.Reach
import CORALean.ContSet.Zonotope.Float.Instances
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# `linearSysDT.*`: the reachable sets, and CORA.cpp's set-based observers

`reach` (`A`, `X0`, `order`, the input sets `U` of the steps, in the state space) gives `R`, `X0`
and the set after each step.
CORA.cpp's observers of `LinearSysDT::observe` in its order, at `nearest` only. A request has
the system (`A`; `C`, `B`, `c`, `D`, `k`, `E`, `F` if any), `u` and `y` (a row per step), `X0`,
and `W`, `V` if any (in the spaces of `E`, `F`); the data is `LinearSysDT.observeDataCoraFloat`.
`observeStripBased` takes `cut` (`alamoFRad`, `columns` or `gain` with `gain`/`gains`, `bravo`
with `choices`, `-1` none) and `order`; `observePropagation` `gain`/`gains` and `order`;
`observeInterval` `gain`. The reply `R` has the estimates, one per measurement.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       17-December-2026
-- Last update:   27-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The data of an observer at the state dimension `n` and the output dimension `p`. -/
private structure aux_Observe (𝕋 : Type) (n p : Nat) where
  A : Mat 𝕋 n n
  C : Mat 𝕋 p n
  X₀ : Zonotope (Vec 𝕋 n)
  W : Zonotope (Vec 𝕋 n)
  V : Zonotope (Vec 𝕋 p)
  y : List (Vec 𝕋 p)
  d : List (Vec 𝕋 n)

/-- A matrix of the wire of the shape `r × c`. -/
private def aux_mat (dops : DtypeOps 𝕋) (r c : Nat) (name : String) (j : Json) :
    Except String (Mat 𝕋 r c) := do
  let ⟨r', M⟩ ← parseMatColsFixed dops.readExact c j
  if h : r' = r then pure (h ▸ M) else throw s!"`{name}` has {r'} rows, expected {r}"

/-- The matrix `name` of the request of the shape `r × c`, if the request has it. -/
private def aux_optMat (dops : DtypeOps 𝕋) (r c : Nat) (name : String) (req : Json) :
    Except String (Option (Mat 𝕋 r c)) :=
  match fieldOpt req name with
  | none => pure none
  | some j => some <$> aux_mat dops r c name j

/-- The vector `name` of the request of the length `n`, if the request has it. -/
private def aux_optVec (dops : DtypeOps 𝕋) (n : Nat) (name : String) (req : Json) :
    Except String (Option (Vec 𝕋 n)) :=
  match fieldOpt req name with
  | none => pure none
  | some j => some <$> parseVecFixed dops.readExact n j

/-- The rows of a matrix of the wire with `c` columns. -/
private def aux_rows (dops : DtypeOps 𝕋) (c : Nat) (j : Json) : Except String (List (Vec 𝕋 c)) := do
  let ⟨r, M⟩ ← parseMatColsFixed dops.readExact c j
  pure ((List.finRange r).map fun i => M i)

/-- The columns of the matrix `name` of the request, else `none`. -/
private def aux_cols (req : Json) (name : String) : Option Nat :=
  (fieldOpt req name).bind fun j => (natField j "cols").toOption

/-- The set `name` of dimension `n`: mapped by `M` (a zonotope in its column space) if the system
has it, the origin if the request has no set. -/
private def aux_set (dops : DtypeOps 𝕋) (n : Nat) (M : Option (Σ r : Nat, Mat 𝕋 n r))
    (name : String) (req : Json) : Except String (Zonotope (Vec 𝕋 n)) :=
  match fieldOpt req name, M with
  | none, _ => pure (Zonotope.point fun _ => zero)
  | some j, none => parseZonotopeFixed dops.readExact n j
  | some j, some ⟨r, M⟩ => do pure (Zonotope.mtimes M (← parseZonotopeFixed dops.readExact r j))

/-- The matrix `name` of the request with `n` rows, its columns read off it, if it has one. -/
private def aux_optMap (dops : DtypeOps 𝕋) (n : Nat) (name : String) (req : Json) :
    Except String (Option (Σ r : Nat, Mat 𝕋 n r)) :=
  match fieldOpt req name with
  | none => pure none
  | some j => do
    let r ← natField j "cols"
    pure (some ⟨r, ← aux_mat dops n r name j⟩)

/-- The system, the sets and the measurements of the request, as the observers read them. -/
private def aux_observe (dops : DtypeOps 𝕋) (req : Json) :
    Except String (Σ n p : Nat, aux_Observe 𝕋 n p) := do
  -- the state matrix and the output matrix (the identity without one)
  let jA ← field req "A"
  let n ← natField jA "cols"
  let A ← aux_mat dops n n "A" jA
  let ⟨p, C⟩ ← match fieldOpt req "C" with
    | some j => parseMatColsFixed dops.readExact n j
    | none => pure ⟨n, fun i j => if i = j then one else zero⟩
  -- the input dimension, the other matrices and the offsets
  let m := ((aux_cols req "B").orElse fun _ => (aux_cols req "D").orElse fun _ =>
    aux_cols req "u").getD 0
  let B ← aux_optMat dops n m "B" req
  let D ← aux_optMat dops p m "D" req
  let c ← aux_optVec dops n "c" req
  let k ← aux_optVec dops p "k" req
  let u ← match fieldOpt req "u" with
    | some j => aux_rows dops m j
    | none => pure []
  let y ← aux_rows dops p (← field req "y")
  -- the sets, the disturbance and the noise mapped by E and F
  let X₀ ← parseZonotopeFixed dops.readExact n (← field req "X0")
  let W ← aux_set dops n (← aux_optMap dops n "E" req) "W" req
  let V ← aux_set dops p (← aux_optMap dops p "F" req) "V" req
  let (ys, ds) := LinearSysDT.observeDataCoraFloat B c D k u y
  pure ⟨n, p, { A, C, X₀, W, V, y := ys, d := ds }⟩

/-- The gain of step `k`: the request's `gains[k]`, or its one `gain`. -/
private def aux_gains (dops : DtypeOps 𝕋) (n p : Nat) (req : Json) :
    Except String (ℕ → Mat 𝕋 n p) := do
  match fieldOpt req "gains" with
  | some j => do
    let Ls ← (← j.getArr?).toList.mapM (aux_mat dops n p "gains")
    pure fun k => Ls.getD k fun _ _ => zero
  | none => do
    let L ← aux_mat dops n p "gain" (← field req "gain")
    pure fun _ => L

/-- VolMin-B's choices: per step, per strip the generator, `-1` for none. -/
private def aux_choices (p : Nat) (req : Json) : Except String (ℕ → Fin p → Option ℕ) := do
  let steps ← (← arrField req "choices").toList.mapM fun s => do
    (← s.getArr?).toList.mapM fun c => do
      let v ← c.getInt?
      pure (if v < 0 then none else some v.toNat)
  pure fun k i => (steps.getD k []).getD i none

/-- The cut of the strip-based observer that the request names. -/
private def aux_cut (dops : DtypeOps 𝕋) (n p : Nat) (req : Json) :
    Except String (LinearSysDT.ObserveStripCutCora 𝕋 n p) := do
  match ← strField req "cut" with
  | "alamoFRad" => pure .alamoFRad
  | "columns" => pure (.columns (← aux_gains dops n p req))
  | "gain" => pure (.gain (← aux_gains dops n p req))
  | "bravo" => pure (.bravo (← aux_choices p req))
  | s => throw s!"`cut` must be alamoFRad, columns, gain or bravo, not `{s}`"

/-- The fields every observer request may have. -/
private def aux_fields : List String :=
  ["A", "B", "c", "C", "D", "k", "E", "F", "u", "y", "X0", "W", "V"]

/-- The zonotopes of the reply. -/
private def aux_zonotopes (dops : DtypeOps 𝕋) {n : Nat} (R : List (Zonotope (Vec 𝕋 n))) : Resp :=
  pure [("R", Json.arr (R.toArray.map (printZonotope dops.showExact)))]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `linearSysDT.reach`: `LinearSysDT.reach` of one step for each input set, at every dtype. -/
def handleLinearSysDTReach (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reach" req ["A", "X0", "U", "order"]
  let jA ← field req "A"
  let n ← natField jA "cols"
  let sys := LinearSysDT.canonicalFloat (← aux_mat dops n n "A" jA)
  let X₀ ← parseZonotopeFixed dops.readExact n (← field req "X0")
  let Us ← (← arrField req "U").toList.mapM (parseZonotopeFixed dops.readExact n)
  match ← natField req "order" with
  | 0 => throw "`order` must be positive"
  | o + 1 =>
    let R := Us.foldl (init := [X₀]) fun R U =>
      sys.reach (S := 𝒵[𝕋]) ⟨R.headD X₀, U, 0, 1⟩ ⟨o + 1, o.succ_pos⟩ :: R
    aux_zonotopes dops R.reverse

/-- `linearSysDT.observeStripBased`: `LinearSysDT.observeStripBasedCoraFloat`. -/
def handleObserveStripBased (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  dops.requireUnguaranteed "observeStripBased"
  checkFields "observeStripBased" req (aux_fields ++ ["cut", "gain", "gains", "choices", "order"])
  let ⟨n, p, o⟩ ← aux_observe dops req
  let cut ← aux_cut dops n p req
  aux_zonotopes dops (LinearSysDT.observeStripBasedCoraFloat o.A o.C cut o.X₀ o.W o.V
    (← natField req "order") o.y o.d)

/-- `linearSysDT.observePropagation`: `LinearSysDT.observePropagationCoraFloat`. -/
def handleObservePropagation (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  dops.requireUnguaranteed "observePropagation"
  checkFields "observePropagation" req (aux_fields ++ ["gain", "gains", "order"])
  let ⟨n, p, o⟩ ← aux_observe dops req
  aux_zonotopes dops (LinearSysDT.observePropagationCoraFloat o.A o.C
    (← aux_gains dops n p req) o.X₀ o.W o.V (← natField req "order") o.y o.d)

/-- `linearSysDT.observeInterval`: `LinearSysDT.observeIntervalCoraFloat`. -/
def handleObserveInterval (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  dops.requireUnguaranteed "observeInterval"
  checkFields "observeInterval" req (aux_fields ++ ["gain"])
  let ⟨n, p, o⟩ ← aux_observe dops req
  let L ← aux_mat dops n p "gain" (← field req "gain")
  let R := LinearSysDT.observeIntervalCoraFloat o.A o.C L o.X₀ o.W o.V o.y o.d
  pure [("R", Json.arr (R.toArray.map (printIntervalVec dops.showExact)))]

/-- Every op of `linearSysDT.`. -/
def linearSysDTOpNames : List String :=
  ["observeStripBased", "observePropagation", "observeInterval", "reach"]

/-- `op` of `linearSysDT.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleLinearSysDTOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "observeStripBased" => some (handleObserveStripBased dops req)
  | "observePropagation" => some (handleObservePropagation dops req)
  | "observeInterval" => some (handleObserveInterval dops req)
  | "reach" => some (handleLinearSysDTReach dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
