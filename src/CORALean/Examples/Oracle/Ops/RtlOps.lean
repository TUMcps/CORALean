import CORALean.Examples.Oracle.Ops.StlCodec
import CORALean.Specification.Rtl.Operations.Basic
import CORALean.Specification.Rtl.Operations.NextFloat

/-!
# The RTL ops: CORA's rtl formulas over STL leaves

`rtl.<name>` runs CORALean's definition of CORA's `@rtl/<name>.m` (Specification/Rtl/Operations/)
on `Rtl 𝕋 (STL.Tree 𝕋 𝕋 n)`, the formulas of reachset temporal logic whose leaves are STL formulas
in `StlCodec`'s format with `n` variables. A formula is `{"op":"all","args":[φ]}` (an STL formula
`φ`), `{"op":"and"|"or","args":[a,b]}` or `{"op":"next","time":t,"args":[a]}`. `and` and `or` take
an absent operand as CORA's empty object. `next` decides CORA's multiple of `0.5` exactly on the
time (`Rtl.nextFloat?`); nothing rounds.

## Inputs
* `dops` – dtype operations
* `op` – op name, without the prefix
* `req` – request

## Output
* the op's reply
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps SoundFloatArithmetic
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An RTL formula of the request (see the module docstring). -/
private partial def aux_parseRtl (dops : DtypeOps 𝕋) (n : Nat) (j : Json) :
    Except String (Rtl 𝕋 (STL.Tree 𝕋 𝕋 n)) := do
  let op ← strField j "op"
  let args ← arrField j "args"
  match op, args.toList with
  | "all", [φ] => pure (.all (← parseStlTree dops n φ))
  | "and", [a, b] => pure (.and (← aux_parseRtl dops n a) (← aux_parseRtl dops n b))
  | "or", [a, b] => pure (.or (← aux_parseRtl dops n a) (← aux_parseRtl dops n b))
  | "next", [a] =>
    pure (.next (← dops.readExact "time" (← scalarField j "time")) (← aux_parseRtl dops n a))
  | _, _ => throw s!"unknown RTL formula `{op}` or wrong number of arguments"

/-- An RTL formula of a reply. -/
private def aux_printRtl (dops : DtypeOps 𝕋) {n : Nat} : Rtl 𝕋 (STL.Tree 𝕋 𝕋 n) → Json
  | .all φ => Json.mkObj [("args", Json.arr #[printStlTree dops φ]), ("op", Json.str "all")]
  | .and a b => Json.mkObj [("args", Json.arr #[aux_printRtl dops a, aux_printRtl dops b]),
      ("op", Json.str "and")]
  | .or a b => Json.mkObj [("args", Json.arr #[aux_printRtl dops a, aux_printRtl dops b]),
      ("op", Json.str "or")]
  | .next t a => Json.mkObj [("args", Json.arr #[aux_printRtl dops a]), ("op", Json.str "next"),
      ("time", Json.str (dops.showExact t))]

/-- The optional formula field `name`: absent is CORA's empty object. -/
private def aux_rtlOpt (dops : DtypeOps 𝕋) (n : Nat) (req : Json) (name : String) :
    Except String (Option (Rtl 𝕋 (STL.Tree 𝕋 𝕋 n))) :=
  match fieldOpt req name with
  | none => pure none
  | some j => some <$> aux_parseRtl dops n j


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `op` of `rtl.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleRtlOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  -- the reply: a formula, or none for CORA's empty object
  let reply {n : Nat} (ψ : Option (Rtl 𝕋 (STL.Tree 𝕋 𝕋 n))) : Resp :=
    pure [("psi", match ψ with
      | some ψ => aux_printRtl dops ψ
      | none => Json.null)]
  let binary (f : ∀ {n : Nat}, Option (Rtl 𝕋 (STL.Tree 𝕋 𝕋 n)) →
      Option (Rtl 𝕋 (STL.Tree 𝕋 𝕋 n)) → Option (Rtl 𝕋 (STL.Tree 𝕋 𝕋 n))) : Resp := do
    checkFields op req ["n", "lhs", "rhs"]
    let n ← natField req "n"
    reply (f (← aux_rtlOpt dops n req "lhs") (← aux_rtlOpt dops n req "rhs"))
  match op with
  -- the constructor of a leaf, and the connectives
  | "rtl" => some (do
    checkFields op req ["n", "phi"]
    let n ← natField req "n"
    reply (some (Rtl.all (τ := 𝕋) (← parseStlTree dops n (← field req "phi")))))
  | "and" => some (binary Rtl.and?)
  | "or" => some (binary Rtl.or?)
  -- the shift, refused unless a multiple of 0.5
  | "next" => some (do
    checkFields op req ["n", "psi", "time"]
    let n ← natField req "n"
    let ψ ← aux_parseRtl dops n (← field req "psi")
    match ψ.nextFloat? (← dops.readExact "time" (← scalarField req "time")) with
    | some ψ' => reply (some ψ')
    | none => throw "next: the time must be a multiple of 0.5 (CORA:wrongValue)")
  | _ => none

/-- Every op of `rtl.`, without the prefix. -/
def rtlOpNames : List String := [ "rtl", "and", "or", "next" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
