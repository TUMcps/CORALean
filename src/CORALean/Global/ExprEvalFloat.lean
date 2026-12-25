module

public import CORALean.Global.ExprFloat

@[expose] public section

/-!
# CORA.cpp's evaluation of a symbolic expression at a point

CORA.cpp's `Evaluator` on tensors (`priv_evaluator.h`, `priv_apply.cpp`) at one point of the
batch: a product or a quotient with a constant scales the other operand (`a * (1 / c)` for
`a / c`), a negation is `a * -1`, an integer power is repeated squaring (`priv_power`), the root
is `sqrt`, the elementary functions are the machine's (`elemOverride`). The machine's `pow` (a
real power other than the root) and atanh are refused, as is a scalar without the machine's
functions. The ranges over a box are `ExprEncloseFloat.lean`'s.

## Inputs
* `a` – the base of the power
* `n` – its exponent

## Output
* the power, the value, or the error CORA.cpp raises (a refusal starts with `unsupported`)
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]

namespace ExprEvalFloat


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The machine's elementary functions, or a refusal. -/
@[step_of ExprData.evalFloat]
def step_elem : Except String (ElemOverride 𝕋) :=
  match elemOverride (𝕋 := 𝕋) with
  | some e => pure e
  | none => throw "unsupported: the scalar has no machine elementary functions"

/-- The machine's square root, or a refusal. -/
@[step_of ExprData.evalFloat]
def step_sqrt (a : 𝕋) : Except String 𝕋 :=
  match sqrtUpOverride (𝕋 := 𝕋) with
  | some r => pure (r 20 a)
  | none => throw "unsupported: the scalar has no machine square root"

/-- `a^n` for `n > 0`: the product of `a^(2^j)` over the set bits `j` of `n`, from the lowest. -/
@[step_of exprPowerFloat]
def step_squareMultiply (a : 𝕋) (n : Nat) : 𝕋 :=
  let rec go : Nat → Nat → 𝕋 → Option 𝕋 → Option 𝕋
    | 0, _, _, r => r
    | fuel + 1, k, base, r =>
      if k = 0 then r
      else
        let r' := if k % 2 = 1 then some (match r with | some x => mulUp x base | none => base)
          else r
        go fuel (k / 2) (if k > 1 then mulUp base base else base) r'
  -- `n` steps are enough, `k` halves in each
  (go n n a none).getD one

/-- The value of an elementary function at `a`. -/
@[step_of ExprData.evalFloat]
def step_fnValue (f : ExprFn) (a : 𝕋) : Except String 𝕋 := do
  let E ← step_elem
  match f with
  | .sin => pure (E.sin a) | .cos => pure (E.cos a) | .tan => pure (E.tan a)
  | .exp => pure (E.exp a) | .log => pure (E.log a)
  | .asin => pure (E.asin a) | .acos => pure (E.acos a) | .atan => pure (E.atan a)
  | .sinh => pure (E.sinh a) | .cosh => pure (E.cosh a) | .tanh => pure (E.tanh a)
  | .asinh => pure (E.asinh a) | .acosh => pure (E.acosh a)
  | .atanh => throw "unsupported: atanh (std::atanh)"

end ExprEvalFloat

open ExprFloat ExprEvalFloat


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `priv_power`: `a^n`, the reciprocal for `n < 0`, `1` for `n = 0`, else repeated squaring. -/
def exprPowerFloat (a : 𝕋) (n : Int) : 𝕋 :=
  if n < 0 then divUp one (step_squareMultiply a (-n).toNat)
  else if n = 0 then one else step_squareMultiply a n.toNat

/-- `Expr::is_zero`: the constant 0. -/
def ExprData.isZeroFloat : ExprData 𝕋 → Bool
  | .const c => le c zero && le zero c
  | _ => false

/-- `Evaluator<Tensor>` at one point `x`: the value of the expression. -/
def ExprData.evalFloat (x : Array 𝕋) : ExprData 𝕋 → Except String 𝕋
  | .const v => pure v
  | .var i => if h : i < x.size then pure x[i]
    else throw "wrong_value: the expression uses a variable the point does not have"
  -- 1. a product or quotient with a constant scales the other operand
  | .mul a (.const s) => do pure (mulUp (← a.evalFloat x) s)
  | .mul (.const s) b => do pure (mulUp (← b.evalFloat x) s)
  | .div a (.const s) => do
    if le s zero && le zero s then pure (divUp (← a.evalFloat x) s)
    else pure (mulUp (← a.evalFloat x) (divUp one s))
  -- 2. the operations of the node, applied to its operands
  | .add a b => do pure (addUp (← a.evalFloat x) (← b.evalFloat x))
  | .sub a b => do pure (addUp (← a.evalFloat x) (FloatOps.neg (← b.evalFloat x)))
  | .mul a b => do pure (mulUp (← a.evalFloat x) (← b.evalFloat x))
  | .div a b => do pure (divUp (← a.evalFloat x) (← b.evalFloat x))
  | .neg a => do pure (mulUp (← a.evalFloat x) (FloatOps.neg one))
  | .pow a n => do pure (exprPowerFloat (← a.evalFloat x) n)
  | .rpow a p => do
    if le p (half one) && le (half one) p then step_sqrt (← a.evalFloat x)
    else throw "unsupported: the real power (std::pow)"
  | .fn f a => do step_fnValue f (← a.evalFloat x)

/-- `Expr::eval_matrix` at the point `x`: the `rows × cols` entries from `first` on, row by row,
`0` for an entry that is the constant 0 (which is not evaluated). -/
def ExprData.evalMatrixFloat (es : Array (ExprData 𝕋)) (first rows cols : Nat) (x : Array 𝕋) :
    Except String (Array 𝕋) :=
  (List.range (rows * cols)).toArray.mapM fun k =>
    let e := es.getD (first + k) (.const zero)
    if e.isZeroFloat then pure zero else e.evalFloat x

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
