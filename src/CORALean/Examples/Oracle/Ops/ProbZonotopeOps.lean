import CORALean.Examples.Oracle.Ops.CheckOps
import CORALean.ContSet.ProbZonotope.Float.Operations.Basic
import CORALean.ContSet.ProbZonotope.Float.Operations.Max
import CORALean.ContSet.ProbZonotope.Float.Operations.RepresentsaEmptySet
import CORALean.ContSet.Zonotope.Float.Operations.Polygon
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# The probabilistic-zonotope ops: CORA's `probZonotope` methods

Adapters over the float definitions `references/coverage/contSet/probZonotope.md` links. The
operand `P` is `{"Z", "cov"}`: the means (`{"c","G","E"}`) and the covariance, an interval matrix
`{"inf","sup"}` or a matrix (a point). A result is `Z` and `cov` (an interval matrix), a box `I`,
`V` with `E`, or `value`. Served at every dtype: `probZonotope` (`Z`, `g`), `plus` (`P2`),
`mtimes` (`M`), `abs`, `project` (`dims`), `reduce` (`order`), `mean`, `sigma`, `representsa`,
`vertices`, `polytope`, `zonotope`, `interval`, `sup` (`m`, `p`), `max` (`m`, `p`, `k`). Not
served: `generators`, `pyramid` (no float definition), `enclose` (the float one maps the means
alone, CORA.cpp the confidence set: they neither agree nor nest).

## Inputs
* none

## Output
* the names of the ops served, or the response fields of an op
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A probabilistic zonotope whose dimension `n` is read off the request. -/
private structure DynProbZonotope (𝕋 : Type) [FloatOps 𝕋] where
  n : Nat
  P : ProbZonotope 𝕋 n

/-- The covariance `j` of dimension `n`: an interval matrix, or a matrix as its point. -/
private def aux_cov (dops : DtypeOps 𝕋) (n : Nat) (j : Json) :
    Except String (Interval (Mat 𝕋 n n)) := do
  if (fieldOpt j "inf").isSome then
    let ⟨r, I⟩ ← parseIntervalMatColsFixed dops.readExact n j
    if h : r = n then pure (h ▸ I) else throw s!"`cov` must be {n}×{n}, not {r}×{n}"
  else
    let ⟨r, M⟩ ← parseMatColsFixed dops.readExact n j
    if h : r = n then pure (Interval.point (h ▸ M))
    else throw s!"`cov` must be {n}×{n}, not {r}×{n}"

/-- The probabilistic zonotope `{"Z", "cov"}` in field `name`. -/
private def aux_parse (dops : DtypeOps 𝕋) (req : Json) (name : String) :
    Except String (DynProbZonotope 𝕋) := do
  let j ← field req name
  let d ← parseZonotope dops.readExact (← field j "Z")
  pure ⟨d.n, ⟨d.Z, ← aux_cov dops d.n (← field j "cov")⟩⟩

/-- The same at an already-known dimension `n`. -/
private def aux_parseFixed (dops : DtypeOps 𝕋) (n : Nat) (req : Json) (name : String) :
    Except String (ProbZonotope 𝕋 n) := do
  let j ← field req name
  pure ⟨← parseZonotopeFixed dops.readExact n (← field j "Z"), ← aux_cov dops n (← field j "cov")⟩

/-- A probabilistic zonotope as the response: `Z` and `cov`. -/
private def aux_print (dops : DtypeOps 𝕋) {n : Nat} (P : ProbZonotope 𝕋 n) :
    List (String × Json) :=
  [("Z", printZonotope dops.showExact P.Z), ("cov", printIntervalMat dops.showExact P.cov)]

/-- The corners of the means as `V` and `E`: the plane's outline, else every corner, `2^20` at
most (`zonotope.vertices`). -/
private def aux_vertices (dops : DtypeOps 𝕋) (op : String) (d : DynProbZonotope 𝕋) : Resp := do
  let out {n : Nat} (V : VPolytope (Vec 𝕋 n)) : Resp :=
    pure [("V", printMat dops.showExact (fun (i : Fin n) (l : Fin V.k) => V.V l i)),
      ("E", printIntervalVec dops.showExact V.I_error)]
  match d with
  | ⟨2, P⟩ => out (Zonotope.polygon P.mean)
  | ⟨_, P⟩ =>
    if P.Z.h ≤ 20 then out P.vPolytope
    else throw s!"{op}: {P.Z.h} generators give 2^{P.Z.h} corners, at most 2^20 are returned"

/-- The confidence set's ops: `m` and the Newton steps `p`. -/
private def aux_confidence (dops : DtypeOps 𝕋) (op : String) (req : Json) :
    Except String (DynProbZonotope 𝕋 × 𝕋 × Nat) := do
  checkFields op req ["P", "m", "p"]
  pure (← aux_parse dops req "P", ← dops.readExact "m" (← scalarField req "m"), ← natField req "p")


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every op of `probZonotope.`, without the prefix. -/
def probZonotopeOpNames : List String :=
  [ "abs", "interval", "max", "mean", "mtimes", "plus", "polytope", "probZonotope",
    "project", "reduce", "representsa", "sigma", "sup", "vertices", "zonotope" ]

/-- `op` of `probZonotope.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleProbZonotopeOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "abs" => some (do
      checkFields op req ["P"]
      pure (aux_print dops (← aux_parse dops req "P").P.abs))
  | "interval" => some (do
      let (d, m, p) ← aux_confidence dops op req
      pure [("I", printIntervalVec dops.showExact (ProbZonotope.interval p d.P m))])
  | "max" => some (do
      checkFields op req ["P", "m", "p", "k"]
      let d ← aux_parse dops req "P"
      let m ← dops.readExact "m" (← scalarField req "m")
      match d.P.max m (← natField req "p") (← natField req "k") with
      | some v => valueScalar dops.showExact v
      | none => pure [("value", Json.null)])
  | "mean" => some (do
      checkFields op req ["P"]
      pure [("Z", printZonotope dops.showExact (← aux_parse dops req "P").P.mean)])
  -- the maps and sums
  | "mtimes" => some (do
      checkFields op req ["M", "P"]
      let d ← aux_parse dops req "P"
      let ⟨_, M⟩ ← parseMatColsFixed dops.readExact d.n (← field req "M")
      pure (aux_print dops (ProbZonotope.mtimes M d.P)))
  | "plus" => some (do
      checkFields op req ["P", "P2"]
      let d ← aux_parse dops req "P"
      pure (aux_print dops (d.P.plus (← aux_parseFixed dops d.n req "P2"))))
  -- the corners of the means, and the constructor
  | "polytope" | "vertices" => some (do
      checkFields op req ["P"]
      aux_vertices dops op (← aux_parse dops req "P"))
  | "probZonotope" => some (do
      checkFields op req ["Z", "g"]
      let d ← parseZonotope dops.readExact (← field req "Z")
      let ⟨_, g⟩ ← parseMatRowsFixed dops.readExact d.n (← field req "g")
      pure (aux_print dops (ProbZonotope.ofGenerators d.Z g)))
  -- the projection and the reduction keep the covariance's entries
  | "project" => some (do
      checkFields op req ["P", "dims"]
      let d ← aux_parse dops req "P"
      let ⟨_, dims⟩ ← indexArrField req "dims" d.n
      pure (aux_print dops (d.P.project dims)))
  | "reduce" => some (do
      checkFields op req ["P", "order"]
      let d ← aux_parse dops req "P"
      pure (aux_print dops (d.P.reduceGirard (← natField req "order"))))
  -- the tests and the fields
  | "representsa" => some (do
      checkFields op req ["P", "type", "tol"]
      checkTol op req
      let d ← aux_parse dops req "P"
      match ← strField req "type" with
      | "emptySet" => valueBool d.P.representsaEmptySet
      | t => throw s!"representsa: `type` must be emptySet, not `{t}`")
  | "sigma" => some (do
      checkFields op req ["P"]
      pure [("cov", printIntervalMat dops.showExact (← aux_parse dops req "P").P.cov)])
  -- the confidence set
  | "sup" => some (do
      let (d, m, p) ← aux_confidence dops op req
      valueScalar dops.showExact (ProbZonotope.sup p d.P m))
  | "zonotope" => some (do
      let (d, m, p) ← aux_confidence dops op req
      pure [("Z", printZonotope dops.showExact (ProbZonotope.zonotope p d.P m))])
  | _ => handleProbZonotopeCheckOp dops op req

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
