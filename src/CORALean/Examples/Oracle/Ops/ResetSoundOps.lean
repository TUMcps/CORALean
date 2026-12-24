import CORALean.ContDynamics.NonlinearSys.Operations.DynExprIsTotal
import CORALean.Examples.Oracle.Ops.NonlinearSysOps
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.HybridDynamics.Operations.LinearResetResolveFloat
import CORALean.HybridDynamics.Operations.LinearResetSynchronizeFloat
import CORALean.HybridDynamics.Operations.NonlinearResetEvaluateFloat
import CORALean.HybridDynamics.Operations.NonlinearResetFloatModelOfDynExpr
import CORALean.HybridDynamics.Operations.NonlinearResetLiftFloat
import CORALean.HybridDynamics.Operations.NonlinearResetResolveFloat
import CORALean.HybridDynamics.Operations.NonlinearResetSynchronizeFloat
import CORALean.HybridDynamics.Operations.TransitionSynchronizeFloat
import CORALean.HybridDynamics.Operations.TransitionToNonlinearResetFloat

/-!
# The proven resets: `linearReset.*Sound`, `nonlinearReset.*Box`, `transition.synchronizeSound`

The reset algebra in directed rounding, at every dtype. The linear ops reply `A`, `B` and `c` as
interval matrices and an interval vector (`resolveFloat_outer`, `synchronizeFloat_outer`). The
nonlinear ones take resets as trees of `x` and `u` (`parseDynExpr`), compose their interval
extensions and reply the box `Y` over the boxes `X` and `U`: `evaluate_mem_evaluateFloat` with
`FloatModel.ofDynExpr_encloses` and `Encloses.lift`, `.synchronize`, `.resolve`. A tree that is not
total (`DynExpr.isTotal`), a repeated `stateBind` and what `resolve_apply` excludes are refused.

## Inputs
* `dops` – dtype operations
* `op` – op name inside the family
* `req` – request

## Output
* the response fields or an error message; `none` for a name this file does not serve
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The matrix `name` of `j` of the shape `r × c`. -/
private def aux_mat (dops : DtypeOps 𝕋) (r c : Nat) (name : String) (j : Json) :
    Except String (Mat 𝕋 r c) := do
  let ⟨r', M⟩ ← parseMatColsFixed dops.readExact c (← field j name)
  if h : r' = r then pure (h ▸ M) else throw s!"`{name}` has {r'} rows, expected {r}"

/-- The vector `name` of `j` of the length `n`. -/
private def aux_vec (dops : DtypeOps 𝕋) (n : Nat) (name : String) (j : Json) :
    Except String (Vec 𝕋 n) := do
  parseVecFixed dops.readExact n (← field j name)

/-- The set of the indices `idStates` below `n`. -/
private def aux_ids (req : Json) (n : Nat) : Except String (Finset (Fin n)) := do
  let ⟨_, ids⟩ ← indexArrField req "idStates" n
  pure (Finset.univ.filter fun i => (List.finRange _).any (ids · = i))

/-- The total trees `name` of `j` in `n` states and `m` inputs. -/
private def aux_trees (dops : DtypeOps 𝕋) (n m : Nat) (name : String) (j : Json) :
    Except String (Array (DynExpr 𝕋)) := do
  let fs ← (← arrField j name).mapM (parseDynExpr dops n m)
  if fs.all (·.isTotal) then pure fs
  else throw s!"`{name}`: a tree with log, tan, a negative power or a quotient by more than a \
    nonzero constant has no box everywhere"

/-- The tree `i` of the coordinates `fs`. -/
private def aux_tree {q : Nat} (fs : Array (DynExpr 𝕋)) (i : Fin q) : DynExpr 𝕋 :=
  fs.getD i .zero

/-- The interval extension of the trees at the tuning `p`. -/
private def aux_model {n m : Nat} (p : Nat) (fs : Array (DynExpr 𝕋)) :
    NonlinearReset.FloatModel 𝕋 n m fs.size := NonlinearReset.FloatModel.ofDynExpr p (aux_tree fs)

/-- The tuning `k` of the interval functions, 20 without one. -/
private def aux_tuning (req : Json) : Except String Nat :=
  if (fieldOpt req "k").isSome then natField req "k" else pure 20

/-- The box `Y` of a float model over the boxes `X` and `U`. -/
private def aux_reply (dops : DtypeOps 𝕋) {n m q : Nat} (fm : NonlinearReset.FloatModel 𝕋 n m q)
    (X : Interval (Vec 𝕋 n)) (U : Interval (Vec 𝕋 m)) : List (String × Json) :=
  [("Y", printIntervalVec dops.showExact (fm.evaluateFloat X U))]

/-- The box `name` of dimension `n`. -/
private def aux_box (dops : DtypeOps 𝕋) (n : Nat) (name : String) (req : Json) :
    Except String (Interval (Vec 𝕋 n)) := do
  parseIntervalVecFixed dops.readExact n (← field req name)


/-- A component of `resolve`: its state columns in the joint state, the binds of its inputs,
`[c, i]` with `c = -1` for the global input `i`, its output `C x + D u + q` or the trees `h`. -/
private structure Component (𝕋 : Type) (N : Nat) where
  n : Nat
  p : Nat
  stateBind : Fin n → Fin N
  binds : Array (Int × Nat)
  C : Mat 𝕋 p n
  D : Mat 𝕋 p binds.size
  q : Vec 𝕋 p
  h : Array (DynExpr 𝕋)

/-- The component `j` of a joint state of dimension `N`; `trees` if its output is given by trees. -/
private def aux_component (dops : DtypeOps 𝕋) (N : Nat) (trees : Bool) (j : Json) :
    Except String (Component 𝕋 N) := do
  let ⟨n, sb⟩ ← indexArrField j "stateBind" N
  let binds ← (← arrField j "inputBinds").mapM fun b => do
    match (b.getArr?.toOption.getD #[]).toList with
    | [c, i] => match c.getInt?, i.getNat? with
      | .ok c, .ok i => pure (c, i)
      | _, _ => throw "`inputBinds`: a bind is `[c, i]`"
    | _ => throw "`inputBinds`: a bind is `[c, i]`"
  -- the output as trees, or as matrices with zero for `D` and `q` where they are left out
  if trees then
    let h ← aux_trees dops n binds.size "h" j
    pure ⟨n, h.size, sb, binds, fun _ _ => zero, fun _ _ => zero, fun _ => zero, h⟩
  else
    let ⟨p, C⟩ ← parseMatColsFixed dops.readExact n (← field j "C")
    let D ← if (fieldOpt j "D").isSome then aux_mat dops p binds.size "D" j
      else pure fun _ _ => zero
    let q ← if (fieldOpt j "q").isSome then aux_vec dops p "q" j else pure fun _ => zero
    pure ⟨n, p, sb, binds, C, D, q, #[]⟩

/-- The largest global index plus one. -/
private def aux_globals {N : Nat} (comps : Array (Component 𝕋 N)) : Nat :=
  comps.foldl (fun g c => c.binds.foldl (fun g b => if b.1 < 0 then max g (b.2 + 1) else g) g) 0

/-- The source of a bind, none if it names no input or output. -/
private def aux_source {N : Nat} (comps : Array (Component 𝕋 N)) (g : Nat) (b : Int × Nat) :
    Option (ResolveSource comps.size (fun c => comps[c].p) g) :=
  if b.1 < 0 then if h : b.2 < g then some (.global ⟨b.2, h⟩) else none
  else if hc : b.1.toNat < comps.size then
    if hl : b.2 < comps[b.1.toNat].p then some (.output ⟨b.1.toNat, hc⟩ ⟨b.2, hl⟩) else none
  else none

/-- The sources of all inputs. -/
private def aux_sources {N : Nat} (comps : Array (Component 𝕋 N)) (g : Nat) :
    Except String (∀ i : Fin comps.size, Fin comps[i].binds.size →
      ResolveSource comps.size (fun c => comps[c].p) g) :=
  if h : ∀ (i : Fin comps.size) (j : Fin comps[i].binds.size),
      (aux_source comps g comps[i].binds[j]).isSome then
    pure fun i j => (aux_source comps g comps[i].binds[j]).get (h i j)
  else throw "`inputBinds`: a bind names no output of a component"


/-- Whether an entry is `0`; a NaN is not. -/
private def aux_isZero (a : 𝕋) : Bool := le a zero && le zero a

/-- Whether the tree reads no input `j` with `bad j`. -/
private def aux_avoids (bad : Nat → Bool) : DynExpr 𝕋 → Bool
  | .zero | .one | .const _ | .x _ => true
  | .u j => !bad j
  | .add a b | .sub a b | .mul a b | .div a b => aux_avoids bad a && aux_avoids bad b
  | .neg a | .sin a | .cos a | .exp a | .sqrt a | .log a | .atan a | .tan a | .pow a _ =>
    aux_avoids bad a

/-- What `resolve` needs of the components to be the closed loop (`resolve_apply`): every state of a
component is bound once, and its output reads global inputs only. -/
private def aux_checkResolve {N : Nat} (comps : Array (Component 𝕋 N)) : Except String Unit := do
  for k in comps do
    if !(List.ofFn k.stateBind).Nodup then throw "`stateBind` repeats a state"
    -- an input bound to an output is local
    let isLocal : Nat → Bool := fun j => (k.binds[j]?.map fun b => decide (0 ≤ b.1)).getD true
    let reads := (List.finRange k.binds.size).any fun j => isLocal j &&
      (List.finRange k.p).any fun l => !aux_isZero (k.D l j)
    if reads || !k.h.all (aux_avoids isLocal) then
      throw "an output reads an input that is bound to an output"


/-- `linearReset.synchronizeSound`: `LinearReset.synchronizeFloat`. -/
private def aux_linearSynchronize (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "synchronizeSound" req ["resets", "idStates"]
  let resets ← arrField req "resets"
  let some r0 := resets[0]? | throw "synchronizeSound: needs at least one reset"
  let n ← natField (← field r0 "A") "rows"
  let parsed ← resets.mapM fun r => do pure (← aux_mat dops n n "A" r, ← aux_vec dops n "c" r)
  let out := LinearReset.synchronizeFloat (fun j : Fin parsed.size => parsed[j].1)
    (fun j => parsed[j].2) (← aux_ids req n)
  let A : Interval (Mat 𝕋 n n) := ⟨out.1.1, out.1.2⟩
  pure [("A", printIntervalMat dops.showExact A),
    ("c", printIntervalVec dops.showExact ⟨out.2.1, out.2.2⟩)]

/-- `linearReset.resolveSound`: `LinearReset.resolveFloat`. -/
private def aux_linearResolve (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "resolveSound" req ["A", "B", "c", "components"]
  let N ← natField (← field req "A") "rows"
  let comps ← (← arrField req "components").mapM (aux_component dops N false)
  let g := aux_globals comps
  let sources ← aux_sources comps g
  let B ← aux_mat dops N (∑ i : Fin comps.size, comps[i].binds.size) "B" req
  aux_checkResolve comps
  -- the inputs of a component reach its own states only
  if !(List.finRange comps.size).all fun i => (List.finRange comps[i].binds.size).all fun j =>
      (List.finRange N).all fun a => aux_isZero (B a (finSigmaFinEquiv ⟨i, j⟩)) ||
        (List.ofFn comps[i].stateBind).contains a then
    throw "resolveSound: an input of a component reaches a state of another one"
  let out := LinearReset.resolveFloat (← aux_mat dops N N "A" req) B (← aux_vec dops N "c" req)
    (fun i => comps[i].C) (fun i => comps[i].D) (fun i => comps[i].q) (fun i => comps[i].stateBind)
    sources
  pure [("A", printIntervalMat dops.showExact out.1),
    ("B", printIntervalMat dops.showExact out.2.1), ("c", printIntervalVec dops.showExact out.2.2)]

/-- `linearReset.nonlinearResetBox`: `Transition.toNonlinearResetFloat` over a box. -/
private def aux_linearNonlinear (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "nonlinearResetBox" req ["A", "c", "X"]
  let n ← natField (← field req "A") "rows"
  let e : Transition (fun _ => Unit) Unit 𝕋 n :=
    ⟨(), ← aux_mat dops n n "A" req, ← aux_vec dops n "c" req, ()⟩
  pure (aux_reply dops e.toNonlinearResetFloat (← aux_box dops n "X" req)
    ⟨fun i => i.elim0, fun i => i.elim0⟩)


/-- `nonlinearReset.evaluateBox`: the interval extension of the trees `f`. -/
private def aux_evaluate (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "evaluateBox" req ["n", "m", "f", "X", "U", "k"]
  let (n, m) := (← natField req "n", ← natField req "m")
  let fm := aux_model (← aux_tuning req) (← aux_trees dops n m "f" req)
  pure (aux_reply dops fm (← aux_box dops n "X" req) (← aux_box dops m "U" req))

/-- `nonlinearReset.liftBox`: `NonlinearReset.FloatModel.lift`. -/
private def aux_lift (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "liftBox" req ["f", "N", "M", "stateBind", "inputBind", "identity", "X", "U", "k"]
  let (N, M) := (← natField req "N", ← natField req "M")
  let ⟨n, sb⟩ ← indexArrField req "stateBind" N
  let ⟨m, ib⟩ ← indexArrField req "inputBind" M
  let fs ← aux_trees dops n m "f" req
  -- the enclosure needs every state bound once
  if !(List.ofFn sb).Nodup then throw "liftBox: `stateBind` repeats a state"
  let id := (fieldOpt req "identity" >>= (·.getBool? |>.toOption)).getD false
  if fs.size ≠ n then throw s!"liftBox: `f` has {fs.size} trees, `stateBind` {n} states"
  let fm : NonlinearReset.FloatModel 𝕋 n m n :=
    NonlinearReset.FloatModel.ofDynExpr (← aux_tuning req) (aux_tree fs)
  pure (aux_reply dops (fm.lift N M sb ib id) (← aux_box dops N "X" req)
    (← aux_box dops M "U" req))

/-- `nonlinearReset.synchronizeBox`: `NonlinearReset.FloatModel.synchronize`. -/
private def aux_synchronize (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "synchronizeBox" req ["n", "m", "resets", "idStates", "X", "U", "k"]
  let (n, m) := (← natField req "n", ← natField req "m")
  let resets ← (← arrField req "resets").mapM fun r => do
    let fs ← aux_trees dops n m "f" (Json.mkObj [("f", r)])
    if fs.size = n then pure fs else throw s!"synchronizeBox: a reset has {n} trees"
  let p ← aux_tuning req
  let fms : Fin resets.size → NonlinearReset.FloatModel 𝕋 n m n := fun j =>
    NonlinearReset.FloatModel.ofDynExpr p (aux_tree resets[j])
  pure (aux_reply dops (NonlinearReset.FloatModel.synchronize fms (← aux_ids req n))
    (← aux_box dops n "X" req) (← aux_box dops m "U" req))

/-- `nonlinearReset.resolveBox`: `NonlinearReset.FloatModel.resolve`. -/
private def aux_resolve (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "resolveBox" req ["n", "f", "components", "X", "U", "k"]
  let N ← natField req "n"
  let comps ← (← arrField req "components").mapM (aux_component dops N true)
  let g := aux_globals comps
  let sources ← aux_sources comps g
  let M := ∑ i : Fin comps.size, comps[i].binds.size
  aux_checkResolve comps
  let fs ← aux_trees dops N M "f" req
  if fs.size ≠ N then throw s!"resolveBox: `f` has {fs.size} trees, expected {N}"
  let p ← aux_tuning req
  let fm : NonlinearReset.FloatModel 𝕋 N M N :=
    NonlinearReset.FloatModel.ofDynExpr p (aux_tree fs)
  -- the outputs of the components, by their own trees
  let outputs := fun i : Fin comps.size => (NonlinearReset.FloatModel.ofDynExpr p
    (aux_tree comps[i].h) : NonlinearReset.FloatModel 𝕋 comps[i].n comps[i].binds.size comps[i].p)
  let out := fm.resolve (fun i => (outputs i).f) (fun i => comps[i].stateBind) sources
  pure (aux_reply dops out (← aux_box dops N "X" req) (← aux_box dops g "U" req))


/-- `transition.synchronizeSound`: `Transition.synchronizeFloat`. -/
private def aux_transition (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "synchronizeSound" req ["n", "transitions", "idStates", "locID"]
  let n ← natField req "n"
  let locs ← natArrField req "locID"
  let parsed ← (← arrField req "transitions").mapM fun j => do
    let T : Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k)) Nat 𝕋 n :=
      ⟨← parseHPolytopeFixed dops.readExact n (← field j "guard"), ← aux_mat dops n n "A" j,
        ← aux_vec dops n "c" j, ← natField j "target"⟩
    pure (← indexField j "component" locs.size, T)
  let out := Transition.synchronizeFloat (L := fun _ => Nat)
    (fun i : Fin parsed.size => parsed[i].1) (fun i => parsed[i].2) (← aux_ids req n)
    (fun c : Fin locs.size => locs[c])
  -- the interval coefficients as an interval matrix and an interval vector
  let A : Interval (Mat 𝕋 n n) := ⟨fun a b => (out.W a b).inf, fun a b => (out.W a b).sup⟩
  pure [("guard", printHPolytope dops.showExact out.guard),
    ("A", printIntervalMat dops.showExact A),
    ("c", printIntervalVec dops.showExact ⟨fun a => (out.w a).inf, fun a => (out.w a).sup⟩),
    ("target", Json.arr (Array.ofFn fun c => Lean.toJson (out.target c)))]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `op` of `linearReset.`, run; `none` for a name this file does not serve. -/
def handleLinearResetSoundOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "synchronizeSound" => some (aux_linearSynchronize dops req)
  | "resolveSound" => some (aux_linearResolve dops req)
  | "nonlinearResetBox" => some (aux_linearNonlinear dops req)
  | _ => none

/-- `op` of `nonlinearReset.`, run; `none` for a name this file does not serve. -/
def handleNonlinearResetBoxOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "evaluateBox" => some (aux_evaluate dops req)
  | "liftBox" => some (aux_lift dops req)
  | "synchronizeBox" => some (aux_synchronize dops req)
  | "resolveBox" => some (aux_resolve dops req)
  | _ => none

/-- `op` of `transition.`, run; `none` for a name this file does not serve. -/
def handleTransitionSoundOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "synchronizeSound" => some (aux_transition dops req)
  | _ => none

/-- The ops of `linearReset.` of this file. -/
def linearResetSoundOpNames : List String :=
  [ "synchronizeSound", "resolveSound", "nonlinearResetBox" ]

/-- The ops of `nonlinearReset.` of this file. -/
def nonlinearResetBoxOpNames : List String :=
  [ "evaluateBox", "liftBox", "synchronizeBox", "resolveBox" ]

/-- The ops of `transition.` of this file. -/
def transitionSoundOpNames : List String := [ "synchronizeSound" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
