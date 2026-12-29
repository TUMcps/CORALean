import CORALean.ContSet.Capsule.Float.Operations.RandPointFloat
import CORALean.ContSet.Interval.Float.Operations.RandCornerFloat
import CORALean.ContSet.Interval.Float.Operations.RandPointFloat
import CORALean.ContSet.PolyZonotope.Float.Operations.RandPointFloat
import CORALean.ContSet.Zonotope.Float.Operations.RandPointFloat
import CORALean.ContSet.EmptySet.Real.Operations.Basic
import CORALean.Examples.Oracle.Ops.PolyZonotopeCodec
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.Examples.Oracle.Ops.StlCodec
import CORALean.Global.Float.Sqrt

/-!
# The random points of sets from the draws of the client

Each op takes the set and the random numbers that the client drew, one column per point, checks that
they lie in their range and returns the points as rows.

## Inputs
* `dops` – dtype operations
* `cls` – class of the set
* `name` – name of the operation after the dot
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The matrix of the field `name`, of `r` rows and `c` columns. -/
private def aux_mat (dops : DtypeOps 𝕋) (req : Json) (name : String) (r c : ℕ) :
    Except String (Fin r → Fin c → 𝕋) := do
  let d ← parseMatDyn dops.readExact (← field req name)
  if h : d.r = r ∧ d.c = c then
    pure fun i j => d.M (Fin.cast h.1.symm i) (Fin.cast h.2.symm j)
  else throw s!"`{name}` must be {r}×{c}, not {d.r}×{d.c}"

/-- Every entry of `X` lies in `[lo, hi]`. -/
private def aux_inRange {r c : ℕ} (name : String) (lo hi : 𝕋) (X : Fin r → Fin c → 𝕋) :
    Except String Unit :=
  if (List.finRange r).all fun i => (List.finRange c).all fun j =>
      FloatOps.le lo (X i j) && FloatOps.le (X i j) hi then pure ()
  else throw s!"`{name}` has a draw outside its range"

/-- The points `p` (one per column) as the rows of the reply. -/
private def aux_reply (dops : DtypeOps 𝕋) {n N : ℕ} (p : Fin N → Fin n → 𝕋) : Resp :=
  pure [("P", printMat dops.showExact (r := N) (c := n) fun k i => p k i)]

/-- The points of a zonotope at the factors `B`. -/
private def aux_zonotope (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "randPoint" req ["c", "G", "B"]
  let ⟨n, c⟩ ← parseVecDyn dops.readExact (← field req "c")
  let G ← parseMatDyn dops.readExact (← field req "G")
  let B ← parseMatDyn dops.readExact (← field req "B")
  let Gn ← aux_mat dops req "G" n G.c
  let Bn ← aux_mat dops req "B" G.c B.c
  aux_inRange "B" (FloatOps.neg FloatOps.one) FloatOps.one Bn
  aux_reply dops fun k => Zonotope.randPointFloat (fun i => c i) (fun i j => Gn i j) fun j => Bn j k

/-- The points of an interval at the fractions `U`, or its corners at the points `X`. -/
private def aux_interval (dops : DtypeOps 𝕋) (name : String) (req : Json) : Resp := do
  checkFields name req ["lo", "hi", "U", "X", "snap"]
  let ⟨n, lo⟩ ← parseVecDyn dops.readExact (← field req "lo")
  let hi ← parseVecFixed dops.readExact n (← field req "hi")
  if !(List.finRange n).all fun i => FloatOps.le (lo i) (hi i) then throw "empty interval"
  if name = "randPoint" then
    let U ← parseMatDyn dops.readExact (← field req "U")
    let Un ← aux_mat dops req "U" n U.c
    aux_inRange "U" FloatOps.zero FloatOps.one Un
    let snap ← boolFieldOr req "snap" false
    aux_reply dops fun k =>
      Interval.randPointFloat snap (fun i => lo i) (fun i => hi i) fun i => Un i k
  else
    let X ← parseMatDyn dops.readExact (← field req "X")
    let Xn ← aux_mat dops req "X" X.r n
    aux_reply dops fun k =>
      Interval.randCornerFloat (fun i => lo i) (fun i => hi i) fun i => Xn k i

/-- The points of a capsule at the draws `X` of the directions, `s` and `t`. -/
private def aux_capsule (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "randPoint" req ["c", "g", "r", "X", "s", "t", "extreme"]
  let ⟨n, c⟩ ← parseVecDyn dops.readExact (← field req "c")
  let g ← parseVecFixed dops.readExact n (← field req "g")
  let r ← dops.readExact "r" (← scalarField req "r")
  let X ← parseMatDyn dops.readExact (← field req "X")
  let Xn ← aux_mat dops req "X" n X.c
  let s ← aux_mat dops req "s" 1 X.c
  let t ← aux_mat dops req "t" 1 X.c
  if !FloatOps.le FloatOps.zero r then throw "the capsule is empty"
  aux_inRange "s" (FloatOps.neg FloatOps.one) FloatOps.one s
  aux_inRange "t" FloatOps.zero FloatOps.one t
  if !(List.finRange X.c).all fun k => (List.finRange n).any fun i =>
      !(FloatOps.le (Xn i k) FloatOps.zero && FloatOps.le FloatOps.zero (Xn i k)) then
    throw "a direction of only zeros"
  let extreme ← boolFieldOr req "extreme" false
  aux_reply dops fun k => Capsule.randPointFloat (sqrtUp 0) extreme (fun i => c i)
    (fun i => g i) r (fun i => Xn i k) (s 0 k) (t 0 k)

/-- The points of a polynomial zonotope at the factors `A` and `B`. -/
private def aux_polyZonotope (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "randPoint" req ["Z", "A", "B"]
  let Z ← field req "Z"
  let ⟨n, _⟩ ← parseVecDyn dops.readExact (← field Z "c")
  let pZ ← parsePolyZonotopeFixed dops.readExact n Z
  let A ← parseMatDyn dops.readExact (← field req "A")
  let An ← aux_mat dops req "A" pZ.p A.c
  let Bn ← aux_mat dops req "B" pZ.q A.c
  aux_inRange "A" (FloatOps.neg FloatOps.one) FloatOps.one An
  aux_inRange "B" (FloatOps.neg FloatOps.one) FloatOps.one Bn
  aux_reply dops fun k => PolyZonotope.randPointFloat (fun i => pZ.c i) (fun i j => pZ.G j i)
    pZ.E (fun i j => pZ.GI j i) (fun j => An j k) fun j => Bn j k


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `<class>.randPoint` and `interval.randCorner`, run; `none` for a name this file does not
serve. -/
@[noinline, nospecialize]
def handleRandPointOp (dops : DtypeOps 𝕋) (cls name : String) (req : Json) : Option Resp :=
  match cls, name with
  | "zonotope", "randPoint" => some (aux_zonotope dops req)
  | "interval", "randPoint" => some (aux_interval dops name req)
  | "interval", "randCorner" => some (aux_interval dops name req)
  | "capsule", "randPoint" => some (aux_capsule dops req)
  | "polyZonotope", "randPoint" => some (aux_polyZonotope dops req)
  | "emptySet", "randPoint" => some (do
      checkFields name req ["n"]
      let n ← natField req "n"
      aux_reply dops (n := n) (N := (Real.EmptySet.randPoint (⟨⟩ : Real.EmptySet n)).length)
        fun _ _ => FloatOps.zero)
  | _, _ => none

/-- Every op of this file, with its class. -/
def randPointOpNames : List String :=
  [ "capsule.randPoint", "emptySet.randPoint", "interval.randCorner", "interval.randPoint",
    "polyZonotope.randPoint", "zonotope.randPoint" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
