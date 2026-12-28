import CORALean.ContSet.VPolytope.Float.Operations.MatMul
import CORALean.ContSet.VPolytope.Float.Operations.MatPolytope
import CORALean.ContSet.VPolytope.Float.Operations.Mpower
import CORALean.ContSet.VPolytope.Float.Operations.Vec
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# The matrix-polytope ops: CORA's `matPolytope` methods

A matrix polytope is `VPolytope (Mat 𝕋 r c)`: `V`, the list of its vertex matrices, and optionally
the error box `E`. `mtimes` takes `mP` and `mP2`: the products of every vertex of `mP` with every
one of `mP2`, the latter fastest. `mpower` takes `exponent`. `polytope` stacks the columns of every
vertex and replies a vertex polytope `P`. `ofPolytope` is CORA's `polytope/matPolytope`: every
vertex of the vertex polytope `P` as a column.

## Inputs
* `dops` – dtype operations
* `op` – name of the operation after the dot
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A matrix polytope whose shape is a runtime value. -/
private structure aux_Dyn (𝕋 : Type) where
  r : Nat
  c : Nat
  P : VPolytope (Mat 𝕋 r c)

/-- The matrix polytope in field `name`, its shape read off the first vertex. -/
private def aux_parse (dops : DtypeOps 𝕋) (req : Json) (name : String) :
    Except String (aux_Dyn 𝕋) := do
  let j ← field req name
  let Vs ← (← arrField j "V").mapM (parseMatDyn dops.readExact)
  let some first := Vs[0]? | throw s!"`{name}` needs at least one vertex"
  let Ws : Array (Mat 𝕋 first.r first.c) ← Vs.mapM fun d => do
    if h : d.r = first.r ∧ d.c = first.c then pure (h.1 ▸ h.2 ▸ d.M)
    else throw s!"`{name}`: a vertex is {d.r}×{d.c}, expected {first.r}×{first.c}"
  let E : Interval (Mat 𝕋 first.r first.c) ← match fieldOpt j "E" with
    | none => pure ⟨fun _ _ => FloatOps.zero, fun _ _ => FloatOps.zero⟩
    | some ej => do
      let b ← parseBoxMat dops.readExact ej
      if h : b.r = first.r ∧ b.c = first.c then pure (h.1 ▸ h.2 ▸ b.I)
      else throw s!"`E` is {b.r}×{b.c}, expected {first.r}×{first.c}"
  pure ⟨first.r, first.c, { k := Ws.size, V := fun l => Ws[l], I_error := E }⟩

/-- The matrix polytope `P` as the field `mP`. -/
private def aux_set (dops : DtypeOps 𝕋) {r c : Nat} (P : VPolytope (Mat 𝕋 r c)) : String × Json :=
  ("mP", Json.mkObj
    [ ("V", Json.arr (Array.ofFn fun l : Fin P.k => printMat dops.showExact (P.V l))),
      ("E", printIntervalMat dops.showExact P.I_error) ])


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `op` of `matPolytope.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleMatPolytopeOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  -- the constructed matrix polytope and its vertices as vectors
  | "build" => some (do
    checkFields op req ["mP"]
    let a ← aux_parse dops req "mP"
    pure [aux_set dops a.P, ("P", printVPolytope dops.showExact (VPolytope.vec a.P))])
  | "mtimes" => some (do
    checkFields op req ["mP", "mP2"]
    let a ← aux_parse dops req "mP"
    let b ← aux_parse dops req "mP2"
    if h : b.r = a.c then pure [aux_set dops (VPolytope.matMul a.P (h ▸ b.P))]
    else throw s!"mtimes: the inner dimensions {a.c} and {b.r} differ")
  | "mpower" => some (do
    checkFields op req ["mP", "exponent"]
    let a ← aux_parse dops req "mP"
    if h : a.c = a.r then
      let P : VPolytope (Mat 𝕋 a.r a.r) := h ▸ a.P
      pure [aux_set dops (VPolytope.mpower P (← natField req "exponent"))]
    else throw s!"mpower: `mP` must be square, not {a.r}×{a.c}")
  -- between matrices and vectors
  | "polytope" => some (do
    checkFields op req ["mP"]
    let a ← aux_parse dops req "mP"
    pure [("P", printVPolytope dops.showExact (VPolytope.vec a.P))])
  | "ofPolytope" => some (do
    checkFields op req ["P"]
    let d ← parseVPolytope dops.readExact (← field req "P")
    pure [aux_set dops (VPolytope.matPolytope d.P)])
  | _ => none

/-- Every op of this file, without the `matPolytope.` prefix. -/
def matPolytopeOpNames : List String := [ "build", "mpower", "mtimes", "ofPolytope", "polytope" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
