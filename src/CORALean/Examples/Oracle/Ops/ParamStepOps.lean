import CORALean.ContDynamics.LinParamSys.Operations.InitReachInputDependenceFloat
import CORALean.ContDynamics.LinParamSys.Operations.ReachConstFloat
import CORALean.ContDynamics.NonlinParamSys.Operations.ParamStepFloat
import CORALean.Examples.Oracle.Ops.NonlinearSysOps

/-!
# The steps at uncertain constant parameters

`linParamSys.reachConst` is `LinParamSys.reachConstFloat`, `linParamSys.initReachInputDependence`
the definition of its name, `nonlinParamSys.linearize` is `NonlinParamSys.linearizeParamFloat`, and
`nonlinParamSys.step` one step of `NonlinParamSys.paramStepFloat` with
the dynamics as trees whose inputs are `(u, p)`; with `zonotopeOrder` its sets are reduced, as
CORA's `post` does. The wire shapes are in `experiments/oracle/README.md`.

## Inputs
* none

## Output
* the names of the ops; `handleParamStepOp` runs one of them
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `a` as an exact fraction. -/
private def aux_ratOf : ExactScalar → ℚ
  | .dy ⟨m, e⟩ => if e ≥ 0 then (m * 2 ^ e.toNat : ℤ) else (m : ℚ) / (2 ^ (-e).toNat : ℕ)
  | .decNeg m d => (m : ℚ) / (10 ^ d : ℕ)

/-- The square matrix zonotope `A` of the request. -/
private def aux_system (dops : DtypeOps 𝕋) (req : Json) :
    Except String (Σ n : Nat, Zonotope (Mat 𝕋 n n)) := do
  let ⟨n, cols, A⟩ ← parseMatZonotope dops.readExact (← field req "A")
  if h : cols = n then pure ⟨n, h ▸ A⟩ else throw s!"`A` must be square, not {n}×{cols}"

/-- A matrix of the request with `n` rows and `m` columns. -/
private def aux_matrix (dops : DtypeOps 𝕋) (n m : Nat) (j : Json) : Except String (Mat 𝕋 n m) := do
  let ⟨rows, M⟩ ← parseMatColsFixed dops.readExact m j
  if h : rows = n then pure (h ▸ M) else throw s!"a matrix has {rows} rows, expected {n}"

/-- `linParamSys.reachConst`. -/
private def aux_reachConst (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reachConst" req ["A", "B", "c", "X0", "U", "uTrans", "tFinal", "timeStep",
    "taylorTerms", "intermediateTerms", "zonotopeOrder"]
  let ⟨n, A⟩ ← aux_system dops req
  let dU ← parseZonotope dops.readExact (← field req "U")
  let B ← aux_matrix dops n dU.n (← field req "B")
  let c ← parseVecFixed dops.readExact n (← field req "c")
  let uTrans ← parseVecFixed dops.readExact dU.n (← field req "uTrans")
  let X₀ ← parseZonotopeFixed dops.readExact n (← field req "X0")
  let options : LinearSys.ReachFloatOptions 𝕋 :=
    { Δt := ← dops.readExact "timeStep" (← scalarField req "timeStep"),
      η := ← natField req "taylorTerms", ρ := ← natField req "zonotopeOrder" }
  match LinParamSys.reachConstFloat A (some B) c uTrans
      ⟨X₀, dU.Z, 0, aux_ratOf (← scalarField req "tFinal")⟩ (← natField req "intermediateTerms")
      options with
  | none => throw "reachConst: needs 2 <= intermediateTerms < taylorTerms for several generators, \
      a whole number of steps and a remainder"
  | some Rs => pure [
      ("timeInterval", Json.arr (Rs.toArray.map (printZonotope dops.showExact ·.Rti))),
      ("timePoint", Json.arr (Rs.toArray.map (printZonotope dops.showExact ·.Rtp)))]

/-- `linParamSys.initReachInputDependence`. -/
private def aux_inputDependence (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "initReachInputDependence" req ["A", "uConst", "V", "R", "timeStep",
    "taylorTerms", "intermediateTerms", "zonotopeOrder"]
  let ⟨n, A⟩ ← aux_system dops req
  let u ← parseZonotopeFixed dops.readExact n (← field req "uConst")
  let V ← parseZonotopeFixed dops.readExact n (← field req "V")
  let R ← parseZonotopeFixed dops.readExact n (← field req "R")
  if h : u.h = A.h then
    match LinParamSys.initReachInputDependenceFloat A u.c (fun i => u.G (i.cast h.symm)) V R
        (← dops.readExact "timeStep" (← scalarField req "timeStep"))
        (← natField req "intermediateTerms") (← natField req "taylorTerms")
        (← natField req "zonotopeOrder") with
    | none => throw "initReachInputDependence: an order is out of range, or no remainder"
    | some (Rti, Rtp) => pure [("timeInterval", printZonotope dops.showExact Rti),
        ("timePoint", printZonotope dops.showExact Rtp)]
  else throw s!"`uConst` has {u.h} generators, expected the {A.h} of `A`"

/-- `nonlinParamSys.linearize`: the expansion point of a step from `R` and the two sets there. -/
private def aux_linearize (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "linearize" req ["n", "m", "q", "f", "p", "R", "U", "P", "timeStep"]
  let q ← natField req "q"
  let ⟨n, m', fm⟩ ← parseDynModel dops req
  let P ← parseIntervalVecFixed dops.readExact q (← field req "P")
  if h : m' = m' - q + q then
    let fm : NonlinearSys.FloatHessModel 𝕋 n (m' - q + q) := h ▸ fm
    let U ← parseZonotopeFixed dops.readExact (m' - q) (← field req "U")
    let R ← parseZonotopeFixed dops.readExact n (← field req "R")
    match NonlinParamSys.linearizeParamFloat fm U P
        (← dops.readExact "timeStep" (← scalarField req "timeStep")) R with
    | none => throw "linearize: a tree is not certified smooth over the parameters"
    | some (xs, A, B) =>
      if !noNaN (𝕋 := 𝕋) (xs, (A.c, A.G), B.c, B.G) then throw "linearize: a float is NaN"
      else pure [("xs", printVec dops.showExact xs), ("A", printMatZonotope dops.showExact A),
        ("B", printMatZonotope dops.showExact B)]
  else throw s!"{q} parameters of the {m'} inputs of the trees"

/-- `nonlinParamSys.step`. -/
private def aux_paramStep (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "step" req ["n", "m", "q", "f", "p", "R", "U", "P", "error", "timeStep",
    "taylorTerms", "intermediateTerms", "zonotopeOrder", "enlarge", "fuel"]
  let q ← natField req "q"
  let ⟨n, m', fm⟩ ← parseDynModel dops req
  let P ← parseIntervalVecFixed dops.readExact q (← field req "P")
  if h : m' = m' - q + q then
    let m := m' - q
    let fm : NonlinearSys.FloatHessModel 𝕋 n (m + q) := h ▸ fm
    let U ← match fieldOpt req "U" with
      | some j => parseZonotopeFixed dops.readExact m j
      | none => pure (Zonotope.origin m)
    let err ← match fieldOpt req "error" with
      | some j => parseVecFixed dops.readExact n j
      | none => pure fun _ => FloatOps.zero
    let R ← parseZonotopeFixed dops.readExact n (← field req "R")
    let step := NonlinParamSys.paramStepFloat fm U P
      (← dops.readExact "timeStep" (← scalarField req "timeStep"))
      (← natField req "intermediateTerms") (← natField req "taylorTerms")
      (← dops.readExact "enlarge" (← scalarField req "enlarge")) (← natField req "fuel") R err
    -- the sets reduced, as after the first step
    let reduce ← match fieldOpt req "zonotopeOrder" with
      | some _ => do
        let ρ ← natField req "zonotopeOrder"
        pure fun Z : Zonotope (Vec 𝕋 n) => Reduce.reduce Z ρ
      | none => pure id
    match step with
    | none => throw "step: the error loop failed, a tree is not certified smooth, or an order is \
        out of range"
    | some (Rti, Rtp, l) =>
      if !noNaN (𝕋 := 𝕋) (Rti, Rtp, l) then throw "step: a float of the result is NaN"
      else pure [("timeInterval", printZonotope dops.showExact (reduce Rti)),
        ("timePoint", printZonotope dops.showExact (reduce Rtp)),
        ("error", printVec dops.showExact l)]
  else throw s!"{q} parameters of the {m'} inputs of the trees"


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every op of this file, with its class. -/
def paramStepOpNames : List String :=
  ["linParamSys.initReachInputDependence", "linParamSys.reachConst", "nonlinParamSys.linearize",
    "nonlinParamSys.step"]

/-- `<class>.<name>`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleParamStepOp (dops : DtypeOps 𝕋) (cls name : String) (req : Json) : Option Resp :=
  match cls, name with
  | "linParamSys", "initReachInputDependence" => some (aux_inputDependence dops req)
  | "linParamSys", "reachConst" => some (aux_reachConst dops req)
  | "nonlinParamSys", "linearize" => some (aux_linearize dops req)
  | "nonlinParamSys", "step" => some (aux_paramStep dops req)
  | _, _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
