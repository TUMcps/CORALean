import CORALean.ContDynamics.LinearARX.Operations.GeneralOutputFloat
import CORALean.ContDynamics.LinearARX.Operations.ReachFloat
import CORALean.ContDynamics.LinearARX.Operations.SimulateFloat
import CORALean.ContDynamics.LinearARX.Operations.WithNoise
import CORALean.ContDynamics.LinearSys.Operations.NonlinearSysDynExpr
import CORALean.ContDynamics.LinearSysDT.Operations.GeneralOutputFloat
import CORALean.ContDynamics.LinearSysDT.Operations.SimulateFloat
import CORALean.ContDynamics.NonlinearARX.Operations.GeneralOutputDynExpr
import CORALean.ContDynamics.NonlinearSysDT.Operations.GeneralOutputDynExpr
import CORALean.ContDynamics.NonlinearSysDT.Operations.SimulateDynExpr
import CORALean.Examples.Oracle.Ops.LinearSysDTOps
import CORALean.Examples.Oracle.Ops.NonlinearSysOps
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# Runs and general output models of discrete-time and ARX systems

`simulate` and `computeGO` of `linearSysDT.`, `linearARX.`, `nonlinearSysDT.` and `nonlinearARX.`,
`nonlinearARX.nonlinearSysDT` and `linearSys.nonlinearSys`, at every dtype and in the order of
CORA.cpp, whose numbers they are at `nearest`. Every box and matrix of a reply holds the exact one
(`mem_simulateFloat`, `mem_simulateDynExpr`, `generalOutputFloat_outer`,
`generalOutputDynExpr_outer`). A nonlinear system is given by trees (`parseDynExpr`), refused where
a tree is not certified smooth on the boxes of the run. Fields: the README.

## Inputs
* `dops` – dtype operations
* `cls` – class of the op
* `op` – op name inside the class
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

/-- The matrix `name` of the shape `r × c`, zero if the request has none. -/
private def aux_mat (dops : DtypeOps 𝕋) (r c : Nat) (name : String) (j : Json) :
    Except String (Mat 𝕋 r c) := do
  match fieldOpt j name with
  | none => pure fun _ _ => zero
  | some M =>
    let ⟨r', M⟩ ← parseMatColsFixed dops.readExact c M
    if h : r' = r then pure (h ▸ M) else throw s!"`{name}` has {r'} rows, expected {r}"

/-- The vector `name` of the length `n`, zero if the request has none. -/
private def aux_vec (dops : DtypeOps 𝕋) (n : Nat) (name : String) (j : Json) :
    Except String (Vec 𝕋 n) :=
  match fieldOpt j name with
  | none => pure fun _ => zero
  | some v => parseVecFixed dops.readExact n v

/-- The square matrix `A` of the request. -/
private def aux_square (dops : DtypeOps 𝕋) (req : Json) : Except String (Σ n : Nat, Mat 𝕋 n n) := do
  let n ← natField (← field req "A") "rows"
  pure ⟨n, ← aux_mat dops n n "A" req⟩

/-- The number of columns of the matrix `name`, 0 without it. -/
private def aux_cols (name : String) (j : Json) : Except String Nat :=
  match fieldOpt j name with
  | none => pure 0
  | some M => natField M "cols"

/-- The signal `name`, a row of `m` numbers per time point and at least `K` of them; zero without
it. -/
private def aux_signal (dops : DtypeOps 𝕋) (m K : Nat) (name : String) (j : Json) :
    Except String (ℕ → Vec 𝕋 m) := do
  match fieldOpt j name with
  | none => pure fun _ _ => zero
  | some M =>
    let ⟨r, M⟩ ← parseMatColsFixed dops.readExact m M
    if K ≤ r then pure fun k => if h : k < r then M ⟨k, h⟩ else fun _ => zero
    else throw s!"`{name}` has {r} time points, expected at least {K}"

/-- The number of time points, 1 to 1000. -/
private def aux_steps (req : Json) : Except String Nat := do
  let K ← natField req "K"
  if 1 ≤ K && K ≤ 1000 then pure K else throw "`K` must be from 1 to 1000"

/-- The tuning `k` of the interval functions, 20 without one. -/
private def aux_tuning (req : Json) : Except String Nat :=
  if (fieldOpt req "k").isSome then natField req "k" else pure 20

/-- One box per time point. -/
private def aux_boxes (dops : DtypeOps 𝕋) {n : Nat} (L : List (Interval (Vec 𝕋 n))) : Json :=
  Json.arr (L.toArray.map (printIntervalVec dops.showExact))

/-- One matrix per time point. -/
private def aux_mats (dops : DtypeOps 𝕋) {r c : Nat} (K : Nat) (M : ℕ → Interval (Mat 𝕋 r c)) :
    Json := Json.arr ((Array.range K).map fun k => printIntervalMat dops.showExact (M k))

/-- One matrix per time point and input. -/
private def aux_mats₂ (dops : DtypeOps 𝕋) {r c : Nat} (K J : Nat)
    (M : ℕ → ℕ → Interval (Mat 𝕋 r c)) : Json :=
  Json.arr ((Array.range K).map fun k => aux_mats dops J (M k))


/-- The system of a request, its absent matrices zero. -/
private def aux_linearSysDT (dops : DtypeOps 𝕋) (req : Json) :
    Except String (Σ n : Nat, LinearSysDT 𝕋 n) := do
  let ⟨n, A⟩ ← aux_square dops req
  -- the dimensions, the output being the state without `C`
  let m ← aux_cols "B" req
  let r ← aux_cols "E" req
  let s ← aux_cols "F" req
  let q ← match fieldOpt req "C" with
    | some C => natField C "rows"
    | none => pure n
  let C : Mat 𝕋 q n ← match fieldOpt req "C" with
    | some _ => aux_mat dops q n "C" req
    | none => pure fun i j => if i.val = j.val then one else zero
  pure ⟨n, { m := m, q := q, r := r, s := s, A := A, B := ← aux_mat dops n m "B" req
             c := ← aux_vec dops n "c" req, C := C, D := ← aux_mat dops q m "D" req
             k := ← aux_vec dops q "k" req, E := ← aux_mat dops n r "E" req
             F := ← aux_mat dops q s "F" req, dt := one }⟩

/-- `linearSysDT.simulate`: `LinearSysDT.simulateFloat`. -/
private def aux_linearSimulate (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "simulate" req ["A", "B", "c", "C", "D", "k", "E", "F", "x0", "u", "w", "v", "K"]
  let ⟨n, sys⟩ ← aux_linearSysDT dops req
  let K ← aux_steps req
  let run := sys.simulateFloat (← aux_vec dops n "x0" req) (← aux_signal dops sys.m K "u" req)
    (← aux_signal dops sys.r (K - 1) "w" req) (← aux_signal dops sys.s K "v" req)
  let L := (List.range K).map run
  pure [("x", aux_boxes dops (L.map (·.1))), ("y", aux_boxes dops (L.map (·.2)))]

/-- `linearSysDT.computeGO`: `LinearSysDT.generalOutputFloat`. -/
private def aux_linearModel (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "computeGO" req ["A", "B", "C", "D", "K"]
  let ⟨_, sys⟩ ← aux_linearSysDT dops req
  let K ← aux_steps req
  let G := sys.generalOutputFloat
  pure [("A", aux_mats dops K G.A), ("B", aux_mats₂ dops K K G.B), ("C", aux_mats dops K G.C),
    ("D", aux_mats₂ dops K K G.D)]


/-- The ARX model of a request: `A` the matrices of the lags 1 to `p`, `B` of the lags 0 to `p`. -/
private def aux_linearARX (dops : DtypeOps 𝕋) (req : Json) :
    Except String (Σ q m p : Nat, LinearARX 𝕋 q m p) := do
  let As ← arrField req "A"
  let Bs ← arrField req "B"
  let (some A0, some B0) := (As[0]?, Bs[0]?) | throw "`A` needs p and `B` p + 1 matrices, p > 0"
  if Bs.size ≠ As.size + 1 then throw "`B` needs one matrix more than `A`"
  let q ← natField A0 "rows"
  let m ← natField B0 "cols"
  -- every matrix of its shape
  let A ← As.mapM fun M => aux_mat dops q q "A" (Json.mkObj [("A", M)])
  let B ← Bs.mapM fun M => aux_mat dops q m "B" (Json.mkObj [("B", M)])
  pure ⟨q, m, As.size, { Abar := fun i => A.getD i fun _ _ => zero
                         Bbar := fun i => B.getD i fun _ _ => zero, dt := one }⟩

/-- `linearARX.simulate`: `LinearARX.simulateFloat`. -/
private def aux_arxSimulate (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "simulate" req ["A", "B", "y0", "u", "K"]
  let ⟨q, m, p, sys⟩ ← aux_linearARX dops req
  let K ← aux_steps req
  let y₀ ← aux_vec dops (p * q) "y0" req
  let run := sys.simulateFloat y₀ (← aux_signal dops m K "u" req)
  pure [("y", aux_boxes dops ((List.range K).map run))]

/-- `linearARX.computeGO`: `LinearARX.generalOutputFloat`. -/
private def aux_arxModel (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "computeGO" req ["A", "B", "K"]
  let ⟨q, m, p, sys⟩ ← aux_linearARX dops req
  let K ← aux_steps req
  let G := (sys.generalOutputFloat K).toArray
  let C := fun k => ((G[k]?).map (·.C)).getD (Interval.point fun (_ : Fin q) (_ : Fin (p * q)) =>
    zero)
  let D := fun k => ((G[k]?).map (·.D)).getD fun _ => Interval.point fun (_ : Fin q) (_ : Fin m) =>
    zero
  pure [("C", aux_mats dops K C), ("D", aux_mats₂ dops K K D)]

/-- `linearARX.reach`: `LinearARX.reachFloat`, the output sets of the time points `0` to `K - 1`
with the input `u(k)` in `u[k] ⊕ U`; a set `V` of output noise extends the inputs
(`LinearARX.withNoise`). -/
private def aux_arxReach (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reach" req ["A", "B", "Y0", "U", "V", "u", "K"]
  let ⟨q, m, p, sys⟩ ← aux_linearARX dops req
  let K ← aux_steps req
  let Y₀ ← parseZonotopeFixed dops.readExact (p * q) (← field req "Y0")
  let U : Zonotope (Vec 𝕋 m) ← match fieldOpt req "U" with
    | some j => parseZonotopeFixed dops.readExact m j
    | none => pure (Zonotope.point fun _ => zero)
  let u ← aux_signal dops m K "u" req
  let L ← match fieldOpt req "V" with
    | none => pure ((List.range K).map (sys.reachFloat Y₀ U u))
    | some j => do
      let V ← parseZonotopeFixed dops.readExact q j
      pure ((List.range K).map (sys.withNoise.reachFloat Y₀ (U.cartProd V)
        fun k => Fin.append (u k) fun _ => zero))
  if !noNaN (𝕋 := 𝕋) L then throw nanMsg
  pure [("Y", Json.arr (L.toArray.map (printZonotope dops.showExact)))]


/-- The fields `names` of the request that are there, the operands of an evaluation. -/
private def aux_only (req : Json) (names : List String) : Json :=
  Json.mkObj (names.filterMap fun name => (fieldOpt req name).map fun j => (name, j))

/-- `linearSysDT.build`: the constructed system with its time step, then `linearSysDT.reach` of
its `A`. -/
private def aux_linearBuild (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "build" req ["A", "B", "c", "C", "D", "k", "E", "F", "dt", "X0", "U", "order"]
  let ⟨_, sys⟩ ← aux_linearSysDT dops req
  let sys := { sys with dt := ← dops.readExact "dt" (← scalarField req "dt") }
  let reach ← handleLinearSysDTReach dops (aux_only req ["A", "X0", "U", "order"])
  pure ([("A", printMat dops.showExact sys.A), ("B", printMat dops.showExact sys.B),
    ("c", printVec dops.showExact sys.c), ("C", printMat dops.showExact sys.C),
    ("D", printMat dops.showExact sys.D), ("k", printVec dops.showExact sys.k),
    ("E", printMat dops.showExact sys.E), ("F", printMat dops.showExact sys.F),
    ("dt", Json.str (dops.showExact sys.dt))] ++ reach)

/-- `linearARX.build`: the constructed model with its time step, then `linearARX.reach`. -/
private def aux_arxBuild (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "build" req ["A", "B", "dt", "Y0", "U", "V", "u", "K"]
  let ⟨_, _, _, sys⟩ ← aux_linearARX dops req
  let sys := { sys with dt := ← dops.readExact "dt" (← scalarField req "dt") }
  let reach ← aux_arxReach dops (aux_only req ["A", "B", "Y0", "U", "V", "u", "K"])
  pure ([("A", Json.arr (Array.ofFn fun i => printMat dops.showExact (sys.Abar i))),
    ("B", Json.arr (Array.ofFn fun i => printMat dops.showExact (sys.Bbar i))),
    ("dt", Json.str (dops.showExact sys.dt))] ++ reach)

/-- `nonlinearSysDT.simulate`: `NonlinearSysDT.simulateDynExpr`, the state as output without `g`. -/
private def aux_nonlinearSimulate (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "simulate" req ["n", "m", "f", "g", "x0", "u", "K", "k"]
  let (n, m, K) := (← natField req "n", ← natField req "m", ← aux_steps req)
  let fs ← (← arrField req "f").mapM (parseDynExpr dops n m)
  let gs ← if (fieldOpt req "g").isSome then (← arrField req "g").mapM (parseDynExpr dops n m)
    else pure (Array.ofFn fun i : Fin n => DynExpr.x i)
  if fs.size ≠ n then throw s!"`f` has {fs.size} trees, expected {n}"
  match NonlinearSysDT.simulateDynExpr (← aux_tuning req) (fun i : Fin n => fs.getD i .zero)
      (fun i : Fin gs.size => gs.getD i .zero) (← aux_vec dops n "x0" req)
      (← aux_signal dops m K "u" req) K with
  | none => throw "simulate: a tree is not certified smooth on the boxes of the run"
  | some L => pure [("x", aux_boxes dops (L.map (·.1))), ("y", aux_boxes dops (L.map (·.2)))]

/-- `nonlinearSysDT.computeGO`: `NonlinearSysDT.generalOutputDynExpr`. -/
private def aux_nonlinearModel (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "computeGO" req ["n", "m", "f", "g", "x0", "u", "K", "k"]
  let (n, m, K) := (← natField req "n", ← natField req "m", ← aux_steps req)
  let fs ← (← arrField req "f").mapM (parseDynExpr dops n m)
  let gs ← (← arrField req "g").mapM (parseDynExpr dops n m)
  if fs.size ≠ n then throw s!"`f` has {fs.size} trees, expected {n}"
  match NonlinearSysDT.generalOutputDynExpr (← aux_tuning req) (fun i : Fin n => fs.getD i .zero)
      (fun i : Fin gs.size => gs.getD i .zero) (← aux_vec dops n "x0" req)
      (← aux_signal dops m K "u" req) K with
  | none => throw "computeGO: a tree is not certified smooth on the boxes of the run"
  | some G =>
    pure [("x", aux_boxes dops ((List.range K).map G.x)),
      ("y", aux_boxes dops ((List.range K).map G.y)), ("A", aux_mats dops K G.A),
      ("B", aux_mats₂ dops K K G.B), ("C", aux_mats dops K G.C), ("D", aux_mats₂ dops K K G.D)]


/-- The nonlinear ARX model of a request, of the order `p` with `q` outputs and `m` inputs: its
trees read the window of the outputs as `x` and `u(k-p), …, u(k)` as `u`, both oldest first. -/
private def aux_nonlinearARX (dops : DtypeOps 𝕋) (req : Json) :
    Except String (Σ q _m _p : Nat, Fin q → DynExpr 𝕋) := do
  let (p, m) := (← natField req "p", ← natField req "m")
  if p = 0 then throw "`p` must be positive"
  let q := (← arrField req "f").size
  let fs ← (← arrField req "f").mapM (parseDynExpr dops (p * q) ((p + 1) * m))
  pure ⟨q, m, p, fun i => fs.getD i .zero⟩

/-- `nonlinearARX.simulate`: `NonlinearSysDT.simulateDynExpr` of `NonlinearARX.windowTrees`, the
first `p` outputs given. -/
private def aux_nonlinearARXSimulate (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "simulate" req ["p", "m", "f", "y0", "u", "K", "k"]
  let ⟨q, m, p, f⟩ ← aux_nonlinearARX dops req
  let K ← aux_steps req
  let y₀ ← aux_vec dops (p * q) "y0" req
  let u ← aux_signal dops m K "u" req
  -- the outputs after the windows from `0`, …, `K - p - 1` on
  match NonlinearSysDT.simulateDynExpr (← aux_tuning req)
      (NonlinearARX.windowTrees f : Fin (p * q) → DynExpr 𝕋) f y₀ (NonlinearARX.feed p u)
      (K - p) with
  | none => throw "simulate: a tree is not certified smooth on the boxes of the run"
  | some L =>
    let given := (List.finRange p).map fun a =>
      Interval.point fun b : Fin q => y₀ (finProdFinEquiv (a, b))
    pure [("y", aux_boxes dops ((given ++ L.map (·.2)).take K))]

/-- `nonlinearARX.computeGO`: `NonlinearARX.generalOutputDynExpr`, the maps of the windows that end
at the time points `p - 1, …, K - 1` and, as their last block, of the outputs. -/
private def aux_nonlinearARXModel (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "computeGO" req ["p", "m", "f", "y0", "u", "K", "k"]
  let ⟨q, m, p, f⟩ ← aux_nonlinearARX dops req
  let K ← aux_steps req
  if K < p then throw "`K` must be at least `p`"
  let y₀ ← aux_vec dops (p * q) "y0" req
  let u ← aux_signal dops m K "u" req
  let κ ← aux_tuning req
  let Ms ← (List.range (K - p + 1)).mapM fun t =>
    match NonlinearARX.generalOutputDynExpr κ f y₀ u K t with
    | none => throw "computeGO: a tree is not certified smooth on the boxes of the run"
    | some M => pure M
  let out := fun (g : NonlinearARX.WindowMaps 𝕋 q m p → Json) => Json.arr (Ms.toArray.map g)
  -- the errors by the step, the error of the time point `p + j` at `j`
  pure [("W", out fun M => printIntervalVec dops.showExact M.W),
    ("A", out fun M => printIntervalMat dops.showExact M.A),
    ("B", out fun M => aux_mats dops K M.B), ("F", out fun M => aux_mats dops (K - p) M.F)]

/-- `nonlinearARX.nonlinearSysDT`: the next window, the boxes of `NonlinearARX.windowTrees`. -/
private def aux_nonlinearARXConvert (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "nonlinearSysDT" req ["p", "m", "f", "x", "u", "k"]
  let ⟨q, m, p, f⟩ ← aux_nonlinearARX dops req
  let x ← aux_vec dops (p * q) "x" req
  let u ← aux_vec dops ((p + 1) * m) "u" req
  match NonlinearSysDT.simulateDynExpr (← aux_tuning req)
      (NonlinearARX.windowTrees f : Fin (p * q) → DynExpr 𝕋) (NonlinearARX.windowTrees f :
        Fin (p * q) → DynExpr 𝕋) x (fun _ => u) 1 with
  | some [(_, Y)] => pure [("Y", printIntervalVec dops.showExact Y)]
  | _ => throw "nonlinearSysDT: a tree is not certified smooth at the point"

/-- `linearSys.nonlinearSys`: the field and the Jacobian of `LinearSys.nonlinearSysDynExpr`. -/
private def aux_linearSysNonlinear (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "nonlinearSys" req ["A", "X"]
  let ⟨n, A⟩ ← aux_square dops req
  let X ← parseIntervalVecFixed dops.readExact n (← field req "X")
  let U : Interval (Vec 𝕋 0) := ⟨fun i => i.elim0, fun i => i.elim0⟩
  let f := LinearSys.nonlinearSysDynExpr A
  let fm := NonlinearSysDT.FloatJacModel.ofDynExpr 20 f
  if NonlinearSysDT.isRegularOn 20 f X U then
    pure [("Y", printIntervalVec dops.showExact (fm.f X U)),
      ("J", printIntervalMat dops.showExact (fm.jacX X U))]
  else throw "nonlinearSys: the trees are not certified"


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `op` of the class `cls`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleOutputModelOp (dops : DtypeOps 𝕋) (cls op : String) (req : Json) : Option Resp :=
  match cls, op with
  | "linearSysDT", "build" => some (aux_linearBuild dops req)
  | "linearARX", "build" => some (aux_arxBuild dops req)
  | "linearSysDT", "simulate" => some (aux_linearSimulate dops req)
  | "linearSysDT", "computeGO" => some (aux_linearModel dops req)
  | "linearARX", "simulate" => some (aux_arxSimulate dops req)
  | "linearARX", "computeGO" => some (aux_arxModel dops req)
  | "linearARX", "reach" => some (aux_arxReach dops req)
  -- the systems of trees
  | "nonlinearSysDT", "simulate" => some (aux_nonlinearSimulate dops req)
  | "nonlinearSysDT", "computeGO" => some (aux_nonlinearModel dops req)
  | "nonlinearARX", "simulate" => some (aux_nonlinearARXSimulate dops req)
  | "nonlinearARX", "computeGO" => some (aux_nonlinearARXModel dops req)
  | "nonlinearARX", "nonlinearSysDT" => some (aux_nonlinearARXConvert dops req)
  | "linearSys", "nonlinearSys" => some (aux_linearSysNonlinear dops req)
  | _, _ => none

/-- Every op of this file. -/
def outputModelOpNames : List String :=
  [ "linearSysDT.build", "linearARX.build", "linearSysDT.simulate", "linearSysDT.computeGO",
    "linearARX.simulate", "linearARX.computeGO",
    "linearARX.reach",
    "nonlinearSysDT.simulate", "nonlinearSysDT.computeGO", "nonlinearARX.simulate",
    "nonlinearARX.computeGO", "nonlinearARX.nonlinearSysDT", "linearSys.nonlinearSys" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
