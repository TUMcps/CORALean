import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.Specification.SyntaxTree.Operations.ContractFloat

/-!
# `syntaxTree.contract`: the range of an expression and the box where it meets a target

`SyntaxTree.contractFloat` (`contractFloat_sound`) at every dtype: the operators of CORA's
`syntaxTree.m` over a box, forward by the interval of every node and backward by its inverse. A tree
is `{"x": i}` or `{"op", "args"}`; a number `{"const": c}` stands as one operand of `add`, `sub`,
`mul`. `sum` and `prod` fold from the left, `mtimes` is a row times a column, `power` and `mpower`
take a natural `k`, `uplus` is its operand. Fields: the README.

## Inputs
* `dops` – dtype operations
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

/-- The unary operators by name; `power` takes its exponent `k`. -/
private def aux_unaryOp (name : String) (j : Json) : Except String (Option SyntaxTree.Unary) := do
  match name with
  | "power" | "mpower" => pure (some (.power (← natField j "k")))
  | "exp" => pure (some .exp)
  | "log" => pure (some .log)
  | "sqrt" => pure (some .sqrt)
  | "sin" => pure (some .sin)
  | "cos" => pure (some .cos)
  | "tan" => pure (some .tan)
  -- the inverse and the hyperbolic functions
  | "asin" => pure (some .asin)
  | "acos" => pure (some .acos)
  | "atan" => pure (some .atan)
  | "sinh" => pure (some .sinh)
  | "cosh" => pure (some .cosh)
  | "tanh" => pure (some .tanh)
  | "asinh" => pure (some .asinh)
  | "acosh" => pure (some .acosh)
  | "atanh" => pure (some .atanh)
  | "neg" | "uminus" => pure (some .uminus)
  | _ => pure none

/-- The left fold of an operator over at least one tree. -/
private def aux_fold {n : Nat} (op : SyntaxTree.Binary) :
    List (SyntaxTree.Shape 𝕋 n) → Except String (SyntaxTree.Shape 𝕋 n)
  | [] => throw "an operator needs an operand"
  | a :: as => pure (as.foldl (.binary op) a)

/-- An expression of the wire over `n` variables. -/
private partial def aux_shape (dops : DtypeOps 𝕋) (n : Nat) (j : Json) :
    Except String (SyntaxTree.Shape 𝕋 n) := do
  if let some _ := fieldOpt j "x" then
    let i ← natField j "x"
    if h : i < n then return .var ⟨i, h⟩ else throw s!"no variable {i} among {n}"
  let name ← strField j "op"
  let args ← arrField j "args"
  let num (a : Json) : Except String (Option 𝕋) := match fieldOpt a "const" with
    | none => pure none
    | some _ => some <$> (scalarField a "const" >>= dops.readExact "const")
  -- a binary operator, one side of which may be a number
  let binary (op : SyntaxTree.Binary) : Except String (SyntaxTree.Shape 𝕋 n) := do
    let #[a, b] := args | throw s!"`{name}` takes two operands"
    match ← num a, ← num b with
    | none, none => pure (.binary op (← aux_shape dops n a) (← aux_shape dops n b))
    | some c, none => pure (.numLeft op c (← aux_shape dops n b))
    | none, some c => pure (.numRight op (← aux_shape dops n a) c)
    | some _, some _ => throw s!"`{name}` of two numbers"
  match name with
  | "add" | "plus" => binary .plus
  | "sub" | "minus" => binary .minus
  | "mul" | "times" => binary .times
  -- the folds, and one entry of a matrix product
  | "sum" => aux_fold .plus (← args.toList.mapM (aux_shape dops n))
  | "prod" => aux_fold .times (← args.toList.mapM (aux_shape dops n))
  | "mtimes" =>
    let #[r, c] := args | throw "`mtimes` takes a row and a column"
    let row ← (← r.getArr?).toList.mapM (aux_shape dops n)
    let col ← (← c.getArr?).toList.mapM (aux_shape dops n)
    if row.length ≠ col.length then throw "`mtimes`: the row and the column differ in length"
    aux_fold .plus ((row.zip col).map fun (a, b) => .binary .times a b)
  | _ =>
    let #[a] := args | throw s!"`{name}` takes one operand"
    if name = "uplus" then return ← aux_shape dops n a
    let some op ← aux_unaryOp name j | throw s!"no operator `{name}`"
    pure (.unary op (← aux_shape dops n a))

/-- A natural field with a default. -/
private def aux_natOr (req : Json) (name : String) (d : Nat) : Except String Nat :=
  match fieldOpt req name with
  | none => pure d
  | some _ => natField req name

/-- `syntaxTree.contract`: `SyntaxTree.contractFloat`. -/
private def aux_contract (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "contract" req ["tree", "B", "target", "p", "k", "steps"]
  let n ← natField (← field (← field req "B") "inf") "rows"
  let B ← parseIntervalVecFixed dops.readExact n (← field req "B")
  let target ← parseIntervalVecFixed dops.readExact 1 (← field req "target")
  let s ← aux_shape dops n (← field req "tree")
  -- the range of the expression, then the outcome of the way back
  match SyntaxTree.contractFloat (← aux_natOr req "p" 20) (← aux_natOr req "k" 8)
      (← aux_natOr req "steps" 60) s B target with
  | none => throw "refused: a node is not certified over the box, outside the domain of its \
      function, off the principal branch of `tan`, or above the range of the series"
  | some (v, r) =>
    let (status, box) := match r with
      | .ok I => ("ok", printIntervalVec dops.showExact I)
      | .emptySet => ("emptySet", Json.null)
      | .outOfDomain => ("outOfDomain", Json.null)
    pure [("value", printIntervalVec dops.showExact v), ("status", Json.str status), ("box", box)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `op` of `syntaxTree.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleSyntaxTreeOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "contract" => some (aux_contract dops req)
  | _ => none

/-- Every op of this file, without the `syntaxTree.` prefix. -/
def syntaxTreeOpNames : List String := ["contract"]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
