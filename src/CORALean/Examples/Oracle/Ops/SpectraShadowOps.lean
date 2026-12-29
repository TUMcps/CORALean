import CORALean.ContSet.ContSet.Operations.Enclose
import CORALean.ContSet.Conversion.Float.Operations.Basic
import CORALean.ContSet.Conversion.Float.Operations.Capsule_to_SpectraShadow
import CORALean.ContSet.Conversion.Float.Operations.ConZonotope_to_SpectraShadow
import CORALean.ContSet.Conversion.Float.Operations.Ellipsoid_to_SpectraShadow
import CORALean.ContSet.Conversion.Float.Operations.HPolytope_to_SpectraShadow
import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_SpectraShadow
import CORALean.ContSet.SpectraShadow.Float.Instances
import CORALean.ContSet.SpectraShadow.Float.Operations.CartProd
import CORALean.ContSet.SpectraShadow.Float.Operations.ConvHull
import CORALean.ContSet.SpectraShadow.Float.Operations.Empty
import CORALean.ContSet.SpectraShadow.Float.Operations.GenerateESumRep
import CORALean.ContSet.SpectraShadow.Float.Operations.Inf
import CORALean.ContSet.SpectraShadow.Float.Operations.Inter
import CORALean.ContSet.SpectraShadow.Float.Operations.Mtimes
import CORALean.ContSet.SpectraShadow.Float.Operations.Or
import CORALean.ContSet.SpectraShadow.Float.Operations.Plus
import CORALean.ContSet.SpectraShadow.Float.Operations.Project
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# The spectrahedral shadow ops: CORA's `spectraShadow` constructions

A shadow is `{"A0": Mat(k,k), "A": [Mat(k,k), …], "c": Mat(n,1), "G": Mat(n,m), "E": box}`, one
matrix of `A` and one column of `G` per variable; an operand has no `E` (it is zero). `plus`,
`cartProd`, `and`, `convHull`, `or` and `enclose` take `S` and `S2` (`enclose` also `M`);
`mtimes` takes `M`, `project` the 0-based `dims`; `empty` and `inf` take `n`; `generateESumRep`
replies `B0`, `B` and `C`. `ofZonotope`, `ofInterval`, `ofConZonotope`, `ofPolytope`,
`ofEllipsoid`, `ofCapsule` and `ofZonoBundle` are CORA's `spectraShadow(set)`. A set result is
`S`.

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


/-- A shadow whose dimension is a runtime value. -/
structure DynSpectraShadow (𝕋 : Type) where
  n : Nat
  S : SpectraShadow 𝕋 (Vec 𝕋 n)

/-- A square matrix of size `k`. -/
def parseSquare (dops : DtypeOps 𝕋) (k : Nat) (j : Json) : Except String (Mat 𝕋 k k) := do
  let d ← parseMatDyn dops.readExact j
  if h : d.r = k ∧ d.c = k then
    let M : Mat 𝕋 d.r d.r := (h.2.trans h.1.symm) ▸ d.M
    pure (h.1 ▸ M)
  else throw s!"a matrix is {d.r}×{d.c}, expected {k}×{k}"

/-- The shadow in field `name`. -/
def parseSpectraShadow (dops : DtypeOps 𝕋) (req : Json) (name : String) :
    Except String (DynSpectraShadow 𝕋) := do
  let j ← field req name
  let ⟨n, c⟩ ← parseVecDyn dops.readExact (← field j "c")
  let a0 ← parseMatDyn dops.readExact (← field j "A0")
  if h : a0.c = a0.r then
    let A₀ : Mat 𝕋 a0.r a0.r := h ▸ a0.M
    let As ← (← arrField j "A").mapM (parseSquare dops a0.r)
    let ⟨m, G⟩ ← parseMatRowsFixed dops.readExact n (← field j "G")
    if hm : As.size = m then
      pure ⟨n, { k := a0.r, m := m, A₀ := A₀, A := fun l => As[l]'(hm ▸ l.isLt), c := c,
                 G := fun l i => G i l, I_error := Interval.origin n }⟩
    else throw s!"`{name}`: {As.size} matrices in `A` and {m} columns in `G`"
  else throw s!"`{name}`: `A0` must be square"


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Two shadows of one dimension in the fields `S` and `S2`. -/
private def aux_pair (dops : DtypeOps 𝕋) (req : Json) :
    Except String (Σ n : Nat, SpectraShadow 𝕋 (Vec 𝕋 n) × SpectraShadow 𝕋 (Vec 𝕋 n)) := do
  let a ← parseSpectraShadow dops req "S"
  let b ← parseSpectraShadow dops req "S2"
  if h : b.n = a.n then pure ⟨a.n, a.S, h ▸ b.S⟩
  else throw s!"the sets have the dimensions {a.n} and {b.n}"

/-- The shadow `S` as the field `S`. -/
private def aux_set (dops : DtypeOps 𝕋) {n : Nat} (S : SpectraShadow 𝕋 (Vec 𝕋 n)) :
    String × Json :=
  ("S", Json.mkObj
    [ ("A0", printMat dops.showExact S.A₀),
      ("A", Json.arr (Array.ofFn fun l : Fin S.m => printMat dops.showExact (S.A l))),
      ("c", printVec dops.showExact S.c),
      ("G", printMat dops.showExact (fun i l : Fin _ => S.G l i)),
      ("E", printIntervalVec dops.showExact S.I_error) ])


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `op` of `spectraShadow.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleSpectraShadowOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  -- CORA's `spectraShadow(set)`
  | "ofZonotope" => some (do
    checkFields op req ["Z"]
    let d ← parseZonotope dops.readExact (← field req "Z")
    pure [aux_set dops d.Z.spectraShadow])
  | "ofInterval" => some (do
    checkFields op req ["I"]
    let d ← parseBox dops.readExact (← field req "I")
    pure [aux_set dops d.I.spectraShadow])
  | "ofConZonotope" => some (do
    checkFields op req ["cZ"]
    let d ← parseConZonotope dops.readExact (← field req "cZ")
    pure [aux_set dops d.cZ.spectraShadow])
  -- the sets with constraints
  | "ofPolytope" => some (do
    checkFields op req ["P"]
    let d ← parseHPolytope dops.readExact (← field req "P")
    pure [aux_set dops d.P.spectraShadow])
  -- the sets with a matrix or a radius
  | "ofEllipsoid" => some (do
    checkFields op req ["E"]
    let d ← parseEllipsoid dops.readExact (← field req "E")
    pure [aux_set dops d.E.spectraShadow])
  | "ofCapsule" => some (do
    checkFields op req ["C"]
    let d ← parseCapsule dops.readExact (← field req "C")
    pure [aux_set dops d.C.spectraShadow])
  | "ofZonoBundle" => some (do
    checkFields op req ["zB"]
    let d ← parseZonoBundle dops.readExact (← field req "zB")
    pure [aux_set dops d.zB.spectraShadow])
  -- the operations on two shadows
  | "plus" => some (do
    checkFields op req ["S", "S2"]
    let ⟨_, a, b⟩ ← aux_pair dops req
    pure [aux_set dops (a.plus b)])
  | "and" => some (do
    checkFields op req ["S", "S2"]
    let ⟨_, a, b⟩ ← aux_pair dops req
    pure [aux_set dops (a.inter b)])
  | "convHull" => some (do
    checkFields op req ["S", "S2"]
    let ⟨_, a, b⟩ ← aux_pair dops req
    pure [aux_set dops (a.convHull_ b)])
  -- the hulls
  | "or" => some (do
    checkFields op req ["S", "S2"]
    let ⟨_, a, b⟩ ← aux_pair dops req
    pure [aux_set dops (a.or b)])
  -- with a matrix or with operands of two dimensions
  | "enclose" => some (do
    checkFields op req ["S", "M", "S2"]
    let ⟨n, a, b⟩ ← aux_pair dops req
    let M ← parseSquare dops n (← field req "M")
    pure [aux_set dops
      (ContSet.enclose (S := fun k => SpectraShadow 𝕋 (Vec 𝕋 k)) a M b)])
  | "cartProd" => some (do
    checkFields op req ["S", "S2"]
    let a ← parseSpectraShadow dops req "S"
    let b ← parseSpectraShadow dops req "S2"
    pure [aux_set dops (a.S.cartProd b.S)])
  -- the operations on one shadow
  | "mtimes" => some (do
    checkFields op req ["S", "M"]
    let a ← parseSpectraShadow dops req "S"
    let ⟨_, M⟩ ← parseMatColsFixed dops.readExact a.n (← field req "M")
    pure [aux_set dops (a.S.mtimes M)])
  -- the stored shadow of the raw fields, and its projection
  | "build" => some (do
    checkFields op req ["S", "dims"]
    let a ← parseSpectraShadow dops req "S"
    let ⟨_, dims⟩ ← indexArrField req "dims" a.n
    pure [aux_set dops a.S, ("P", (aux_set dops (a.S.project dims)).2)])
  | "project" => some (do
    checkFields op req ["S", "dims"]
    let a ← parseSpectraShadow dops req "S"
    let ⟨_, dims⟩ ← indexArrField req "dims" a.n
    pure [aux_set dops (a.S.project dims)])
  -- the sets of a dimension alone
  | "empty" => some (do
    checkFields op req ["n"]
    pure [aux_set dops (SpectraShadow.empty (𝕋 := 𝕋) (← natField req "n"))])
  | "inf" => some (do
    checkFields op req ["n"]
    pure [aux_set dops (SpectraShadow.Inf (𝕋 := 𝕋) (← natField req "n"))])
  -- the matrices of the existential representation
  | "generateESumRep" => some (do
    checkFields op req ["S"]
    let a ← parseSpectraShadow dops req "S"
    let r := a.S.generateESumRep
    pure [ ("B0", printMat dops.showExact r.B₀),
           ("B", Json.arr (Array.ofFn fun i : Fin a.n => printMat dops.showExact (r.B i))),
           ("C", Json.arr (Array.ofFn fun j : Fin r.q => printMat dops.showExact (r.C j))) ])
  | _ => none

/-- Every op of this file, without the `spectraShadow.` prefix. -/
def spectraShadowOpNames : List String :=
  [ "and", "build", "cartProd", "convHull", "empty", "enclose", "generateESumRep", "inf", "mtimes",
    "ofCapsule", "ofConZonotope", "ofEllipsoid", "ofInterval", "ofPolytope", "ofZonoBundle",
    "ofZonotope", "or", "plus", "project" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
