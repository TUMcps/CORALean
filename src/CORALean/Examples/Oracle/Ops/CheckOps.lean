import CORALean.ContSet.Ellipsoid.Float.Operations.Basic
import CORALean.ContSet.Ellipsoid.Float.Operations.CheckHyperplaneDist
import CORALean.ContSet.Ellipsoid.Float.Operations.CheckLevelSet
import CORALean.ContSet.Ellipsoid.Float.Operations.CheckQuadForm
import CORALean.ContSet.Ellipsoid.Float.Operations.CheckRadius
import CORALean.ContSet.Ellipsoid.Float.Operations.CheckRank
import CORALean.ContSet.Ellipsoid.Float.Operations.CheckStrip
import CORALean.ContSet.Ellipsoid.Float.Operations.CheckVolume
import CORALean.ContSet.HPolytope.Float.Operations.CheckDistance
import CORALean.ContSet.ProbZonotope.Float.Operations.Basic
import CORALean.ContSet.ProbZonotope.Float.Operations.CheckInterval
import CORALean.ContSet.ProbZonotope.Float.Operations.CheckMax
import CORALean.ContSet.ProbZonotope.Float.Operations.CheckZonotope
import CORALean.ContSet.Zonotope.Float.Operations.CheckBoundaryPoint
import CORALean.ContSet.Zonotope.Float.Operations.CheckCapsule
import CORALean.ContSet.Zonotope.Float.Operations.CheckOrthVectors
import CORALean.ContSet.Zonotope.Float.Operations.Basic
import CORALean.ContSet.Zonotope.Float.Operations.CheckVolume
import CORALean.Examples.Oracle.Ops.HullCheckOps
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.Examples.Oracle.Ops.WireScalars

/-!
# The ops that check an answer

CORA.cpp computes an eigenvalue or singular value decomposition, or solves a program; the oracle
does not repeat it but checks the answer, with the witnesses the request carries, exactly over ℚ.
Every op answers `{"value": true}` or `{"value": false}`, and each runs the definition of the same
name, whose theorem says what a `true` proves. Matrices are lists of rows; `n` is the dimension of
the space; directions, generators and points are listed one per row.

## Inputs
* `dops` – dtype operations
* `op` – operation name
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The finite scalar in field `name` as a rational. -/
private def aux_num (dops : DtypeOps 𝕋) (j : Json) (name : String) : Except String ℚ := do
  let v ← field j name
  if !finiteFields j [name] then throw s!"`{name}`: an exact check needs finite values"
  ToRat.toRat <$> readFloatScalar dops name v

/-- The list of finite scalars in field `name`, of any length. -/
private def aux_list (dops : DtypeOps 𝕋) (j : Json) (name : String) : Except String (Array ℚ) := do
  let _ ← field j name
  if !finiteFields j [name] then throw s!"`{name}`: an exact check needs finite values"
  pure ((← readFloatScalars dops j name).map ToRat.toRat)

/-- The list in field `name` as a vector of `n` rationals. -/
private def aux_vector (dops : DtypeOps 𝕋) (j : Json) (name : String) (n : ℕ) :
    Except String (Fin n → ℚ) := do
  let a ← aux_list dops j name
  if a.size ≠ n then throw s!"`{name}` has {a.size} entries, expected {n}"
  pure fun i => a.getD i 0

/-- The rows of field `name`, each of `n` rationals. -/
private def aux_vectors (dops : DtypeOps 𝕋) (j : Json) (name : String) (n : ℕ) :
    Except String (List (Fin n → ℚ)) := do
  let _ ← field j name
  if !finiteFields j [name] then throw s!"`{name}`: an exact check needs finite values"
  let rows ← readFloatRows dops j name n
  pure (rows.toList.map fun r => let a := r.map ToRat.toRat; fun i => a.getD i 0)

/-- The matrix of `m` rows and `n` columns in field `name`. -/
private def aux_matrix (dops : DtypeOps 𝕋) (j : Json) (name : String) (m n : ℕ) :
    Except String (Matrix (Fin m) (Fin n) ℚ) := do
  let rows ← aux_vectors dops j name n
  if rows.length ≠ m then throw s!"`{name}` has {rows.length} rows, expected {m}"
  let a := rows.toArray
  pure fun i => a.getD i (fun _ => 0)

/-- The vectors of a list as the columns of a matrix. -/
private def aux_columns {n : ℕ} (V : List (Fin n → ℚ)) : Matrix (Fin n) (Fin V.length) ℚ :=
  fun i k => V[k] i


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The checks of the ellipsoid. -/
def handleEllipsoidCheckOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "checkRadius" => some (do
    checkFields op req ["n", "Q", "r", "v", "tol"]
    let n ← natField req "n"
    valueBool (Ellipsoid.checkRadius (← aux_num dops req "tol") (← aux_matrix dops req "Q" n n)
      (← aux_num dops req "r") (← aux_vector dops req "v" n)))
  -- the norm and the measure of a point
  | "checkQuadForm" => some (do
    checkFields op req ["n", "Q", "p", "value", "form", "tol"]
    let n ← natField req "n"
    -- the value is the root of the form, or the form minus one
    let v ← aux_num dops req "value"
    let s ← match ← strField req "form" with
      | "norm" => if 0 ≤ v then pure (v ^ 2) else throw "`value`: a norm is not negative"
      | "distance" => pure (v + 1)
      | f => throw s!"`form` must be \"norm\" or \"distance\", not \"{f}\""
    valueBool (Ellipsoid.checkQuadForm (← aux_num dops req "tol") (← aux_matrix dops req "Q" n n)
      (← aux_vector dops req "p" n) s))
  | "checkGram" => some (do
    checkFields op req ["n", "Q", "G", "tol"]
    let n ← natField req "n"
    valueBool (Ellipsoid.checkGram (← aux_num dops req "tol") (← aux_matrix dops req "Q" n n)
      (← aux_vectors dops req "G" n)))
  -- the volume of an ellipsoid
  | "checkVolume" => some (do
    checkFields op req ["n", "Q", "v", "tol"]
    let n ← natField req "n"
    valueBool (Ellipsoid.checkVolume (← aux_num dops req "tol") (← aux_matrix dops req "Q" n n)
      (← aux_num dops req "v")))
  -- the numerical rank by two bases
  | "checkRank" => some (do
    checkFields op req ["n", "Q", "V", "W", "t"]
    let n ← natField req "n"
    let V ← aux_vectors dops req "V" n
    let W ← aux_vectors dops req "W" n
    valueBool (Ellipsoid.checkRank (← aux_num dops req "t") (← aux_matrix dops req "Q" n n)
      (aux_columns V) (aux_columns W)))
  -- the strip, by the S-procedure
  | "checkStrip" => some (do
    checkFields op req ["n", "Q", "q", "C", "y", "phi", "V", "R", "a", "b", "tol"]
    let n ← natField req "n"
    let y ← aux_list dops req "y"
    let m := y.size
    -- the weight of the strip, `I / φ²` or the inverse of the noise shape
    let M : Matrix (Fin m) (Fin m) ℚ ← match fieldOpt req "V" with
      | some _ =>
        match Ellipsoid.inverseExact (← aux_matrix dops req "V" m m) with
        | some M => pure M
        | none => throw "`V` is singular"
      | none =>
        let φ ← aux_num dops req "phi"
        pure (Matrix.diagonal fun _ => 1 / φ ^ 2)
    -- the result, `null` for the empty set
    let R ← match fieldOpt req "R" with
      | none | some Json.null => pure none
      | some R => some <$> ((·, ·) <$> aux_matrix dops R "Q" n n <*> aux_vector dops R "q" n)
    valueBool (Ellipsoid.checkStrip (← aux_num dops req "tol") (← aux_matrix dops req "Q" n n)
      (← aux_vector dops req "q" n) (← aux_matrix dops req "C" m n) (fun i => y.getD i 0) M R
      (← aux_num dops req "a") (← aux_num dops req "b")))
  -- the level set and the boundary points
  | "checkLevelSet" => some (do
    checkFields op req ["n", "Q", "q", "F", "tol"]
    let n ← natField req "n"
    valueBool (Ellipsoid.checkLevelSet (← aux_num dops req "tol") (← aux_matrix dops req "Q" n n)
      (← aux_vector dops req "q" n) (← aux_matrix dops req "F" (n + 1) (n + 1))))
  | "checkPolygon" => some (do
    checkFields op req ["n", "Q", "q", "V", "tol"]
    let n ← natField req "n"
    valueBool (Ellipsoid.checkPolygon (← aux_num dops req "tol") (← aux_matrix dops req "Q" n n)
      (← aux_vector dops req "q" n) (← aux_vectors dops req "V" n)))
  -- the signed distance to a hyperplane
  | "checkHyperplaneDist" => some (do
    checkFields op req ["n", "Q", "q", "a", "beta", "d", "al", "au", "sl", "su", "tol"]
    let n ← natField req "n"
    valueBool (Ellipsoid.checkHyperplaneDist (← aux_num dops req "tol")
      (← aux_matrix dops req "Q" n n) (← aux_vector dops req "q" n) (← aux_vector dops req "a" n)
      (← aux_num dops req "beta") (← aux_num dops req "d") (← aux_num dops req "al")
      (← aux_num dops req "au") (← aux_num dops req "sl") (← aux_num dops req "su")))
  | _ => none

/-- The checks of the zonotope. -/
def handleZonotopeCheckOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "checkVolume" => some (do
    checkFields op req ["n", "G", "v", "tol"]
    let n ← natField req "n"
    let G ← aux_vectors dops req "G" n
    valueBool (Zonotope.checkVolume (← aux_num dops req "tol") (fun k => G[k])
      (← aux_num dops req "v")))
  | "checkRank" => some (do
    checkFields op req ["n", "G", "V", "W", "tol"]
    let n ← natField req "n"
    let G ← aux_vectors dops req "G" n
    let V ← aux_vectors dops req "V" n
    let W ← aux_vectors dops req "W" n
    valueBool (Zonotope.checkRank (← aux_num dops req "tol") (fun k => G[k]) (aux_columns V)
      (aux_columns W)))
  -- orthonormal vectors
  | "checkOrthVectors" => some (do
    checkFields op req ["n", "G", "V", "tol"]
    let n ← natField req "n"
    let G ← aux_vectors dops req "G" n
    let V ← aux_vectors dops req "V" n
    valueBool (Zonotope.checkOrthVectors (← aux_num dops req "tol") (fun k => G[k])
      (fun k => V[k])))
  | "checkBoundaryPoint" => some (do
    checkFields op req ["n", "c", "G", "x", "dir", "beta", "l", "tol"]
    let n ← natField req "n"
    let G ← aux_vectors dops req "G" n
    valueBool (Zonotope.checkBoundaryPoint (← aux_num dops req "tol") (← aux_vector dops req "c" n)
      (fun k => G[k]) (← aux_vector dops req "x" n) (← aux_vector dops req "dir" n)
      (← aux_vector dops req "beta" G.length) (← aux_vector dops req "l" n)))
  | "checkHoldsPoints" => handleHullCheckOp dops op req
  -- every vertex against the segment
  | "checkCapsule" => some (do
    checkFields op req ["n", "c", "G", "cc", "g", "r", "tol"]
    let n ← natField req "n"
    let G ← aux_vectors dops req "G" n
    if 16 < G.length then throw "checkCapsule: at most 16 generators, as every vertex is visited"
    valueBool (Zonotope.checkCapsule (← aux_num dops req "tol") (← aux_vector dops req "c" n) G
      (← aux_vector dops req "cc" n) (← aux_vector dops req "g" n) (← aux_num dops req "r")))
  | _ => none

/-- The checks of the probabilistic zonotope. -/
def handleProbZonotopeCheckOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  -- the largest density of the confidence set
  | "checkMax" => some (do
    checkFields op req ["n", "S", "m", "v", "tol"]
    let n ← natField req "n"
    valueBool (ProbZonotope.checkMax (← aux_num dops req "tol") (← aux_num dops req "m")
      (← aux_matrix dops req "S" n n) (← aux_num dops req "v")))
  | "checkGenerators" => some (do
    checkFields op req ["n", "S", "F", "m", "tol"]
    let n ← natField req "n"
    valueBool (ProbZonotope.checkGenerators (← aux_num dops req "tol") (← aux_num dops req "m")
      (← aux_matrix dops req "S" n n) (← aux_vectors dops req "F" n)))
  | "checkZonotope" => some (do
    checkFields op req ["n", "S", "m", "cm", "Gm", "c", "G", "tol"]
    let n ← natField req "n"
    valueBool (ProbZonotope.checkZonotope (← aux_num dops req "tol") (← aux_num dops req "m")
      (← aux_matrix dops req "S" n n) (← aux_vector dops req "cm" n)
      (← aux_vectors dops req "Gm" n) (← aux_vector dops req "c" n)
      (← aux_vectors dops req "G" n)))
  -- the box of the confidence set
  | "checkInterval" => some (do
    checkFields op req ["n", "S", "m", "cm", "Gm", "F", "inf", "sup", "s", "tol"]
    let n ← natField req "n"
    let s ← match fieldOpt req "s" with
      | none | some Json.null => pure none
      | some _ => some <$> aux_num dops req "s"
    valueBool (ProbZonotope.checkInterval (← aux_num dops req "tol") (← aux_num dops req "m")
      (← aux_matrix dops req "S" n n) (← aux_vector dops req "cm" n)
      (← aux_vectors dops req "Gm" n) (← aux_vectors dops req "F" n)
      (← aux_vector dops req "inf" n) (← aux_vector dops req "sup" n) s))
  | _ => none

/-- The checks of the polytope. -/
def handlePolytopeCheckOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "checkDistance" => some (do
    checkFields op req ["n", "A", "b", "p", "d", "x", "mu", "tol"]
    let n ← natField req "n"
    let b ← aux_list dops req "b"
    let m := b.size
    valueBool (HPolytope.checkDistance (← aux_num dops req "tol") (← aux_matrix dops req "A" m n)
      (fun i => b.getD i 0) (← aux_vector dops req "p" n) (← aux_num dops req "d")
      (← aux_vector dops req "x" n) (← aux_vector dops req "mu" m)))
  | "checkDifference" | "checkInsideRows" => handleHullCheckOp dops op req
  | _ => none

/-- The names of the checks, by class. -/
def checkOpNames : List String :=
  ["checkRadius", "checkQuadForm", "checkGram", "checkVolume", "checkRank", "checkStrip",
      "checkLevelSet", "checkPolygon", "checkHyperplaneDist"].map ("ellipsoid." ++ ·) ++
    ["checkVolume", "checkRank", "checkOrthVectors", "checkBoundaryPoint", "checkCapsule"].map
      ("zonotope." ++ ·) ++
    ["checkGenerators", "checkZonotope", "checkInterval", "checkMax"].map ("probZonotope." ++ ·) ++
    ["polytope.checkDistance"] ++ hullCheckOpNames

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
