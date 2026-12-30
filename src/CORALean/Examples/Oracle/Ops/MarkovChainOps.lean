import CORALean.DiscrDynamics.MarkovChain.Operations.MarginalFloat
import CORALean.DiscrDynamics.MarkovChain.Operations.InputChangeFloat
import CORALean.DiscrDynamics.MarkovChain.Operations.DriveStepFloat
import CORALean.DiscrDynamics.MarkovChain.Operations.BuildFloat
import CORALean.DiscrDynamics.MarkovChain.Operations.ConvertFloat
import CORALean.DiscrDynamics.MarkovChain.Operations.RoadShift
import CORALean.DiscrDynamics.MarkovChain.Operations.StretchFloat
import CORALean.Examples.Oracle.Ops.PartitionOps

/-!
# The Markov chain ops: CORA's `markovchain`

A chain of `states` states (the cells and the outside, state `0`) is given by one square matrix per
input, column = from, row = to. A stored column is its nonzero entries, `states` ascending with
their `values`.

## Inputs
* `dops` – dtype operations
* `op` – name of the operation after the dot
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

/-- One square matrix of size `N` per input, in the field `name`. -/
private def aux_matrices (dops : DtypeOps 𝕋) (req : Json) (name : String) (N : ℕ) :
    Except String (List (Fin N → Fin N → 𝕋)) := do
  (← arrField req name).toList.mapM fun j => do
    let ⟨r, M⟩ ← parseMatColsFixed dops.readExact N j
    if h : r = N then pure (h ▸ M : Mat 𝕋 N N)
    else throw s!"`{name}`: a matrix has {r} rows, expected {N}"

/-- A stored column. -/
private def aux_column (dops : DtypeOps 𝕋) {N : ℕ} (c : List (Fin N × 𝕋)) : Json :=
  Json.mkObj [("states", Lean.toJson (c.map fun e => e.1.val).toArray),
    ("values", Json.arr (c.map fun e => Json.str (dops.showExact e.2)).toArray)]

/-- The stored columns of a matrix. -/
private def aux_columns (dops : DtypeOps 𝕋) {N : ℕ} (M : Fin N → List (Fin N × 𝕋)) : Json :=
  Json.mkObj [("columns", Json.arr ((List.finRange N).map fun j => aux_column dops (M j)).toArray)]

/-- A matrix on the pairs of state and input, the input fastest, as CORA.cpp counts them. -/
private def aux_pairs (dops : DtypeOps 𝕋) {N m : ℕ} (M : Fin N × Fin m → Fin N × Fin m → 𝕋) :
    Json :=
  printMat dops.showExact (fun a b : Fin (N * m) =>
    M (finProdFinEquiv.symm a) (finProdFinEquiv.symm b))


/-- The probabilities of the pairs as a matrix (states, inputs). -/
private def aux_joint (dops : DtypeOps 𝕋) {N m : ℕ} (p : Vector (Vector 𝕋 m) N) : Json :=
  printMat dops.showExact (fun (s : Fin N) (u : Fin m) => p[s][u])

/-- The steps of a driven chain: at every point of time and over every step. -/
private def aux_drive {N m : ℕ} (step : ℕ → Vector (Vector 𝕋 m) N →
    Vector (Vector 𝕋 m) N × Vector (Vector 𝕋 m) N) (start : Vector (Vector 𝕋 m) N) (steps : ℕ) :
    List (Vector (Vector 𝕋 m) N) × List (Vector (Vector 𝕋 m) N) :=
  let out := (List.range steps).foldl (fun acc k =>
    let next := step k (acc.1.headD start)
    (next.2 :: acc.1, next.1 :: acc.2)) ([start], [])
  (out.1.reverse, out.2.reverse)

/-- `markovChain.simulate`: a driven chain from the probabilities `p0` and `q0`. -/
private def aux_simulate (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "simulate" req ["states", "T", "OT", "gamma", "tiny", "p0", "q0", "free", "limits",
    "steps"]
  let N ← natField req "states"
  let T ← aux_matrices dops req "T" N
  let OT ← aux_matrices dops req "OT" N
  if h : OT.length = T.length then
    let m := T.length
    let p0 ← parseVecFixed dops.readExact N (← field req "p0")
    let q0 ← parseVecFixed dops.readExact m (← field req "q0")
    let g ← dops.readExact "gamma" (← scalarField req "gamma")
    let tiny ← dops.readExact "tiny" (← scalarField req "tiny")
    -- a free driver chooses every input alike unless told otherwise
    let count := (List.range m).foldl (fun a _ => FloatOps.addUp a FloatOps.one)
      (FloatOps.zero : 𝕋)
    let free : Fin m → 𝕋 ← match fieldOpt req "free" with
      | none => pure fun _ => FloatOps.divUp FloatOps.one count
      | some j => parseVecFixed dops.readExact m j
    -- the limits of the shares, one matrix for all steps or one per step, else one
    let limits : List (Fin N → Fin m → 𝕋) ← match fieldOpt req "limits" with
      | none => pure []
      | some _ => (← arrField req "limits").toList.mapM fun j => do
        let ⟨r, L⟩ ← parseMatColsFixed dops.readExact m j
        if h : r = N then pure (h ▸ L : Mat 𝕋 N m)
        else throw s!"simulate: limits have {r} rows, expected {N}"
    let steps ← natField req "steps"
    let W : Vector (Vector 𝕋 m) m :=
      Vector.ofFn fun i => Vector.ofFn fun j => MarkovChain.inputChangeFloat m g i j
    let start : Vector (Vector 𝕋 m) N :=
      Vector.ofFn fun s => Vector.ofFn fun u => FloatOps.mulUp (p0 s) (q0 u)
    let step := fun k p => MarkovChain.driveStepFloat tiny (fun u : Fin m => T[u.val])
      (fun u : Fin m => OT[u.val]'(Nat.lt_of_lt_of_eq u.isLt h.symm)) (fun i j => W[i][j]) free
      (fun s u => match limits[k]?.or limits.head? with
        | some L => L s u
        | none => FloatOps.one) (fun s u => p[s][u])
    let out := aux_drive step start steps
    pure [("timePoint", Json.arr (out.1.map (aux_joint dops)).toArray),
      ("timeInterval", Json.arr (out.2.map (aux_joint dops)).toArray)]
  else throw "simulate: one `T` and one `OT` per input"


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `op` of `markovChain.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleMarkovChainOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  -- the stored columns of the given matrices
  | "markovchain" => some (do
    checkFields op req ["dividers", "states", "T", "OT"]
    let ⟨_, P⟩ ← parsePartition dops req
    let N ← natField req "states"
    if N ≠ Float.GridPartition.nrOfCells P + 1 then
      throw "markovchain: the states are the cells and the outside"
    let T ← aux_matrices dops req "T" N
    let OT ← aux_matrices dops req "OT" N
    pure [("T", Json.arr (T.map fun M => aux_columns dops (MarkovChain.columnsFloat M)).toArray),
      ("OT", Json.arr (OT.map fun M => aux_columns dops (MarkovChain.columnsFloat M)).toArray)])
  -- the two columns that `build` writes, of the points at the end and over the step
  | "build" => some (do
    checkFields op req ["dividers", "ends", "during", "tol"]
    let ⟨n, P⟩ ← parsePartition dops req
    let tol ← dops.readExact "tol" (← scalarField req "tol")
    let column := fun name => do
      let ⟨_, M⟩ ← parseMatColsFixed dops.readExact n (← field req name)
      pure (aux_column dops (MarkovChain.sharesFloat P tol (List.ofFn fun k => M k)))
    pure [("T", ← column "ends"), ("OT", ← column "during")])
  -- the columns of `build` copied along the road: the positions of the first dimension
  | "build4road" => some (do
    checkFields op req ["dividers", "ends", "during", "tol", "cell"]
    let ⟨n, P⟩ ← parsePartition dops req
    let tol ← dops.readExact "tol" (← scalarField req "tol")
    let cell ← natField req "cell"
    let N := Float.GridPartition.nrOfCells P + 1
    let positions ← if h : 0 < n then pure (P.nrOfSegments ⟨0, h⟩)
      else throw "build4road: the partition needs a dimension"
    if positions = 0 ∨ cell % positions ≠ 0 ∨ N ≤ cell + 1 then
      throw "build4road: `cell` is a cell at the first position"
    let column := fun name => do
      let ⟨_, M⟩ ← parseMatColsFixed dops.readExact n (← field req name)
      let c := MarkovChain.sharesFloat P tol (List.ofFn fun k => M k)
      let dense : Fin (Float.GridPartition.nrOfCells P + 1) → 𝕋 := fun s =>
        (c.lookup s).getD FloatOps.zero
      pure (printMat dops.showExact (r := Float.GridPartition.nrOfCells P + 1) (c := positions)
        (Matrix.of fun s k =>
          MarkovChain.shiftColumn FloatOps.addUp FloatOps.zero positions k.val dense s))
    pure [("T", ← column "ends"), ("OT", ← column "during")])
  -- a chain over `factor` steps
  | "stretch" => some (do
    checkFields op req ["states", "T", "OT", "factor"]
    let N ← natField req "states"
    let factor ← natField req "factor"
    if factor = 0 then throw "stretch: factor must be at least 1"
    let T ← aux_matrices dops req "T" N
    let OT ← aux_matrices dops req "OT" N
    let out := (T.zip OT).map fun M => MarkovChain.stretchFloat
      (MarkovChain.columnsFloat M.1) (MarkovChain.columnsFloat M.2) factor
    pure [("T", Json.arr (out.map fun M => aux_columns dops M.1).toArray),
      ("OT", Json.arr (out.map fun M => aux_columns dops M.2).toArray)])
  -- the matrices on the pairs of state and input
  | "convertTransitionMatrix" => some (do
    checkFields op req ["states", "T", "OT", "gamma"]
    let N ← natField req "states"
    let γ ← dops.readExact "gamma" (← scalarField req "gamma")
    let T ← aux_matrices dops req "T" N
    let OT ← aux_matrices dops req "OT" N
    if h : OT.length = T.length then
      let out := MarkovChain.convertFloat (fun u : Fin T.length => T[u.val])
        (fun u : Fin T.length => OT[u.val]'(Nat.lt_of_lt_of_eq u.isLt h.symm)) γ
      pure [("T", aux_pairs dops out.1), ("OT", aux_pairs dops out.2.1),
        ("Gamma", aux_pairs dops out.2.2.1),
        ("projMat", printMat dops.showExact (fun s : Fin N => fun b : Fin (N * T.length) =>
          out.2.2.2 s (finProdFinEquiv.symm b)))]
    else throw "convertTransitionMatrix: one `T` and one `OT` per input")
  -- the driven chain, step by step
  | "simulate" => some (aux_simulate dops req)
  -- the probabilities of the segments of one dimension
  | "marginal" => some (do
    checkFields op req ["dividers", "states", "inputs", "p", "dim"]
    let ⟨n, P⟩ ← parsePartition dops req
    let N := Float.GridPartition.nrOfCells P
    let m ← natField req "inputs"
    let ⟨r, p⟩ ← parseMatColsFixed dops.readExact m (← field req "p")
    let dim ← natField req "dim"
    if h : r = N + 1 ∧ dim < n then
      let d : Fin n := ⟨dim, h.2⟩
      let seg : Fin N → Fin (P.nrOfSegments d + 1) := fun c =>
        Fin.ofNat _ (CORALean.GridPartition.i2s P.nrOfSegments (c.val + 1) d)
      let q : Mat 𝕋 (N + 1) m := h.1 ▸ p
      pure [("value", printVec dops.showExact (fun k : Fin (P.nrOfSegments d) =>
        MarkovChain.marginalFloat seg q k.succ))]
    else throw "marginal: one row per state and a dimension of the partition")
  | _ => none

/-- Every op of this file, without the `markovChain.` prefix. -/
def markovChainOpNames : List String :=
  [ "build", "build4road", "convertTransitionMatrix", "marginal", "markovchain", "simulate",
    "stretch" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
