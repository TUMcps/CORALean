import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.NN.Theorems.VnnLibParseIff

/-!
# The op of the VNN-LIB reader

`vnnlib.parse` (`VnnLib.parse`, right over the reals by `VnnLib.parse_iff`): a VNN-LIB text as its
cases, in the numbers of CORA.cpp. A decimal number is rounded to the nearest binary64, ties to
even, and refused beyond its range.

## Inputs
* `dops` – dtype operations
* `op` – name of the operation
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float CORALean.Bench
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The nearest binary64 of a rational number, ties to even; `none` beyond the largest one. -/
private def aux_nearest (q : ℚ) : Option ExactDyadic :=
  if q = 0 then some ⟨0, 0⟩ else
  let a := q.num.natAbs
  -- the exponent of the last bit, first by the lengths, then one less if a bit is missing
  let e₀ : ℤ := (Nat.log2 a : ℤ) - Nat.log2 q.den - 52
  let scaled (e : ℤ) : ℕ × ℕ :=
    if e ≥ 0 then (a, q.den * 2 ^ e.toNat) else (a * 2 ^ (-e).toNat, q.den)
  let e₁ := if (scaled e₀).1 < 2 ^ 52 * (scaled e₀).2 then e₀ - 1 else e₀
  let e := max e₁ (-1074)
  let (u, v) := scaled e
  -- the rounded mantissa
  let (k, r) := (u / v, u % v)
  let m := if 2 * r > v || (2 * r = v && k % 2 = 1) then k + 1 else k
  if e + Nat.log2 m ≥ 1024 then none
  else some ⟨if q < 0 then -(m : ℤ) else m, e⟩

/-- A scalar on the wire, `null` where there is none. -/
private def aux_optional (dops : DtypeOps 𝕋) : Option 𝕋 → Json
  | some x => Json.str (dops.showExact x)
  | none => Json.null

/-- A row `[[variable, coefficient], …]` with its constant. -/
private def aux_row (dops : DtypeOps 𝕋) (row : List (ℕ × 𝕋)) (c : 𝕋) : Json :=
  let entry (t : ℕ × 𝕋) : Json := Json.arr #[Json.num t.1, Json.str (dops.showExact t.2)]
  Json.mkObj
    [ ("row", Json.arr (row.map entry).toArray), ("constant", Json.str (dops.showExact c)) ]

/-- A case: its bounds, relations and polytopes. -/
private def aux_case (dops : DtypeOps 𝕋) (c : VnnLib.Case 𝕋) : Json :=
  let bounds (l : List (Option 𝕋)) : Json := Json.arr (l.map (aux_optional dops)).toArray
  let rows (p : VnnLib.Rows 𝕋) : Json :=
    Json.arr (p.map fun r => aux_row dops r.1 r.2).toArray
  Json.mkObj
    [ ("lo", bounds c.lo), ("hi", bounds c.hi),
      ("relations", Json.arr (c.relations.map fun r => aux_row dops r.row r.constant).toArray),
      ("polytopes", Json.arr (c.polytopes.map rows).toArray) ]

/-- A network: its names and its variables, each with its shape and the number of its first
element. -/
private def aux_network (N : VnnLib.Network) : Json :=
  let declared (output : Bool) : Json :=
    Json.arr ((N.declared.filter (·.output == output)).map fun v => Json.mkObj
      [ ("name", v.name), ("offset", Json.num v.offset),
        ("shape", Json.arr (v.shape.map fun k => Json.num k).toArray) ]).toArray
  Json.mkObj
    [ ("name", N.name), ("equalTo", N.equalTo), ("isomorphicTo", N.isomorphicTo),
      ("inputs", declared false), ("outputs", declared true) ]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `vnnlib.<op>` at the scalar `dops` names; `none` if this file does not serve `op`. -/
def handleVnnLibOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "parse" => some (do
      checkFields "parse" req ["text", "n", "m"]
      if dops.guaranteed then
        throw s!"parse: not served at the guaranteed dtype `{dops.label}`: the numbers of the \
          text are rounded to nearest; use dtype `nearest`"
      let size (name : String) : Except String (Option ℕ) := do
        match fieldOpt req name with
        | none | some Json.null => pure none
        | some _ => pure (some (← natField req name))
      let ofRat (q : ℚ) : Option 𝕋 := do
        (dops.readExact "text" (.dy (← aux_nearest q))).toOption
      let P ← VnnLib.parse ofRat (← strField req "text") (← size "n") (← size "m")
      pure [("version", Json.num P.version), ("inputs", Json.num P.inputs),
        ("outputs", Json.num P.outputs), ("cases", Json.arr (P.cases.map (aux_case dops)).toArray),
        ("networks", Json.arr (P.networks.map aux_network).toArray)])
  | _ => none

/-- Every op of this file, without the `vnnlib.` prefix. -/
def vnnLibOpNames : List String := ["parse"]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
