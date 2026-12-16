module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.Float.RatUp
public import CORALean.Global.StepOf
public import CORALean.Global.ExprData

@[expose] public section

/-!
# CORA.cpp's symbolic expressions: the constructors and the derivative, in its order

CORA.cpp's constructors of `Expr` fold constants: `0 + b` is `b`, `a - 0` is `a`, `0 * b` is `0`,
`1 * b` is `b`, `0 / b` is `0`, `a / 1` is `a`, two constants are added, subtracted or multiplied
in the scalar's rounding, `a^0` is `1`, `a^1` is `a`, a real exponent that is an integer below
`1e9` is an integer power. `a / 0` raises `out_of_domain`. `diffFloat` is CORA.cpp's derivative
by a variable: the sum, product and quotient rules and the chain rule through these constructors.
A real power of a constant is the machine's `pow`, which no scalar here computes: it is refused.

## Inputs
* `a` – the first operand
* `b` – the second operand

## Output
* the expression, or the error CORA.cpp raises (a refusal starts with `unsupported`)
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]

namespace ExprFloat


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The integer `k` as a scalar, exact below `2^53`. -/
@[step_of exprFloorFloat]
def step_int (k : Int) : 𝕋 :=
  if 0 ≤ k then ratUp (k.toNat : ℚ) else FloatOps.neg (ratUp ((-k).toNat : ℚ))

/-- The largest integer `k` in `[lo, hi)` with `k ≤ y`, by halving the range; `lo ≤ y` holds. -/
@[step_of exprFloorFloat]
def step_floorIn (y : 𝕋) : Nat → Int → Int → Int
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi - lo ≤ 1 then lo
    else
      let mid := lo + (hi - lo) / 2
      if le (step_int mid) y then step_floorIn y fuel mid hi else step_floorIn y fuel lo mid

/-- Whether the expression is the constant `v` (CORA.cpp's `==`). -/
@[step_of ExprData.diffFloat]
def step_isConstOf (v : 𝕋) : ExprData 𝕋 → Bool
  | .const c => le c v && le v c
  | _ => false

/-- The value of a constant. -/
@[step_of ExprData.diffFloat]
def step_constValue : ExprData 𝕋 → Option 𝕋
  | .const c => some c
  | _ => none

end ExprFloat

open ExprFloat


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `plus(a, b)`: `0 + b` is `b`, `a + 0` is `a`, two constants add up. -/
def ExprData.plusFloat (a b : ExprData 𝕋) : ExprData 𝕋 :=
  if step_isConstOf zero a then b
  else if step_isConstOf zero b then a
  else match step_constValue a, step_constValue b with
    | some x, some y => .const (addUp x y)
    | _, _ => .add a b

/-- `a - b`: `a - 0` is `a`, two constants subtract. -/
def ExprData.minusFloat (a b : ExprData 𝕋) : ExprData 𝕋 :=
  if step_isConstOf zero b then a
  else match step_constValue a, step_constValue b with
    | some x, some y => .const (addUp x (FloatOps.neg y))
    | _, _ => .sub a b

/-- `times(a, b)`: a factor `0` is `0`, a factor `1` drops, two constants multiply. -/
def ExprData.timesFloat (a b : ExprData 𝕋) : ExprData 𝕋 :=
  if step_isConstOf zero a || step_isConstOf zero b then .const zero
  else if step_isConstOf one a then b
  else if step_isConstOf one b then a
  else match step_constValue a, step_constValue b with
    | some x, some y => .const (mulUp x y)
    | _, _ => .mul a b

/-- `rdivide(a, b)`: `a / 0` raises, `0 / b` is `0`, `a / 1` is `a`. -/
def ExprData.rdivideFloat (a b : ExprData 𝕋) : Except String (ExprData 𝕋) :=
  if step_isConstOf zero b then throw "out_of_domain: an expression divides by the constant 0"
  else if step_isConstOf zero a then pure (.const zero)
  else if step_isConstOf one b then pure a
  else pure (.div a b)

/-- `-a`: a constant is negated. -/
def ExprData.negFloat (a : ExprData 𝕋) : ExprData 𝕋 :=
  match step_constValue a with
  | some x => .const (FloatOps.neg x)
  | none => .neg a

/-- `pow(a, n)`: `a^0` is `1`, `a^1` is `a`. -/
def ExprData.powIntFloat (a : ExprData 𝕋) (n : Int) : ExprData 𝕋 :=
  if n = 0 then .const one else if n = 1 then a else .pow a n

/-- `std::floor(y)`: the largest integer up to `y`, found by halving below `2^52`; from `2^52` on
every double is an integer, and `y` is its own floor. -/
def exprFloorFloat (y : 𝕋) : 𝕋 :=
  let big : 𝕋 := step_int (2 ^ 52)
  let absY := if le zero y then y else FloatOps.neg y
  if ltStrict absY big then step_int (step_floorIn y 60 (-(2 ^ 52 + 1)) (2 ^ 52 + 1)) else y

/-- `pow(a, p)`: an integer below `1e9` is the integer power; a constant base is refused. -/
def ExprData.powRealFloat (a : ExprData 𝕋) (p : 𝕋) : Except String (ExprData 𝕋) :=
  -- 1. `p == std::round(p) && std::abs(p) < 1e9`
  let k := exprFloorFloat p
  let absP := if le zero p then p else FloatOps.neg p
  if le k p && le p k && ltStrict absP (step_int 1000000000) then
    pure (a.powIntFloat (step_floorIn p 40 (-1000000001) 1000000001))
  -- 2. else a real power node; a constant base is refused
  else
    if (step_constValue a).isSome then throw "unsupported: the real power of a constant (std::pow)"
    else pure (.rpow a p)

/-- The derivative by the variable `i`, CORA.cpp's rules through its constructors. -/
def ExprData.diffFloat (i : Nat) : ExprData 𝕋 → Except String (ExprData 𝕋)
  | .const _ => pure (.const zero)
  | .var j => pure (.const (if j = i then one else zero))
  | .add a b => do pure (ExprData.plusFloat (← a.diffFloat i) (← b.diffFloat i))
  | .sub a b => do pure (ExprData.minusFloat (← a.diffFloat i) (← b.diffFloat i))
  -- 1. da * b + a * db
  | .mul a b => do
    let da ← a.diffFloat i
    pure (ExprData.plusFloat (da.timesFloat b) (a.timesFloat (← b.diffFloat i)))
  -- 2. (da * b - a * db) / (b * b)
  | .div a b => do
    let da ← a.diffFloat i
    ExprData.rdivideFloat (ExprData.minusFloat (da.timesFloat b) (a.timesFloat (← b.diffFloat i)))
      (b.timesFloat b)
  | .neg a => do pure (ExprData.negFloat (← a.diffFloat i))
  -- 3. n a^(n-1) da, and p a^(p-1) da
  | .pow a n => do
    let da ← a.diffFloat i
    pure (((ExprData.const (step_int n)).timesFloat (a.powIntFloat (n - 1))).timesFloat da)
  | .rpow a p => do
    let da ← a.diffFloat i
    let q ← a.powRealFloat (addUp p (FloatOps.neg one))
    pure (((ExprData.const p).timesFloat q).timesFloat da)
  | .fn f a => do
    let da ← a.diffFloat i
    let o : ExprData 𝕋 := .const one
    let sq := a.powIntFloat 2
    let inner ← match f with
      | .sin => pure (ExprData.fn .cos a)
      | .cos => pure (ExprData.fn .sin a) -- negated after the product, below
      | .tan => pure (o.plusFloat ((ExprData.fn .tan a).powIntFloat 2))
      | .exp => pure (ExprData.fn .exp a)
      | .log => o.rdivideFloat a
      -- 4. the inverse trigonometric functions
      | .asin => do o.rdivideFloat (← (o.minusFloat sq).powRealFloat (half one))
      | .acos => do pure (ExprData.negFloat (← o.rdivideFloat
          (← (o.minusFloat sq).powRealFloat (half one))))
      | .atan => o.rdivideFloat (sq.plusFloat o)
      -- 5. the hyperbolic functions and their inverses
      | .sinh => pure (ExprData.fn .cosh a)
      | .cosh => pure (ExprData.fn .sinh a)
      | .tanh => pure (o.minusFloat ((ExprData.fn .tanh a).powIntFloat 2))
      | .asinh => do o.rdivideFloat (← (sq.plusFloat o).powRealFloat (half one))
      | .acosh => do o.rdivideFloat ((← (a.minusFloat o).powRealFloat (half one)).timesFloat
          (← (a.plusFloat o).powRealFloat (half one)))
      | .atanh => do pure (ExprData.negFloat (← o.rdivideFloat (sq.minusFloat o)))
    -- 6. cos is -(sin(a) da), the others the factor times da
    match f with
    | .cos => pure (ExprData.negFloat ((ExprData.fn .sin a).timesFloat da))
    | _ => pure (inner.timesFloat da)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
