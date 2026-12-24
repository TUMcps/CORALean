module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.Float.Interfaces
public import CORALean.Global.Float.RatUp
public import CORALean.Global.StepOf
public import CORALean.Global.ExprData

@[expose] public section

/-!
# CORA.cpp's symbolic expressions: the constructors and the derivative, in its order

CORA.cpp's constructors of `Expr` fold constants: `0 + b` is `b`, `a - 0` is `a`, `0 * b` is `0`,
`1 * b` is `b`, `0 / b` is `0`, `a / 1` is `a`, `a^0` is `1`, `a^1` is `a`, and two constants are
added, subtracted or multiplied where the scalar holds the result exactly, else the node stays: the
tree never changes its value (CORA.cpp rounded: `ExprData.exists_fold_ne`). A real exponent that
is an integer below `1e9` is an integer power. `a / 0` raises `out_of_domain`. `diffFloat` is
CORA.cpp's derivative by a variable: the sum, product and quotient rules and the chain rule
through these constructors (`ExprData.diffFloat_hasDerivAt`).

## Inputs
* `v` – a constant

## Output
* the expression, or the error CORA.cpp raises (a refusal starts with `unsupported`)
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       17-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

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

end ExprFloat

open ExprFloat


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether the expression is the constant `v` (CORA.cpp's `==`). -/
def ExprData.isConstOf (v : 𝕋) : ExprData 𝕋 → Bool
  | .const c => le c v && le v c
  | _ => false

/-- The value of a constant. -/
def ExprData.constValue : ExprData 𝕋 → Option 𝕋
  | .const c => some c
  | _ => none

/-- Two constants whose exact result is `q`: the constant `v` if it is `q`, else the node `e`. -/
def ExprData.foldFloat (v : 𝕋) (q : ℚ) (e : ExprData 𝕋) : ExprData 𝕋 :=
  if ToRat.toRat v = q then .const v else e

/-- `plus(a, b)`: `0 + b` is `b`, `a + 0` is `a`, two constants add up where the sum is exact. -/
def ExprData.plusFloat (a b : ExprData 𝕋) : ExprData 𝕋 :=
  if a.isConstOf zero then b
  else if b.isConstOf zero then a
  else match a.constValue, b.constValue with
    | some x, some y => .foldFloat (addUp x y) (ToRat.toRat x + ToRat.toRat y) (.add a b)
    | _, _ => .add a b

/-- `a - b`: `a - 0` is `a`, two constants subtract where the difference is exact. -/
def ExprData.minusFloat (a b : ExprData 𝕋) : ExprData 𝕋 :=
  if b.isConstOf zero then a
  else match a.constValue, b.constValue with
    | some x, some y =>
      .foldFloat (addUp x (FloatOps.neg y)) (ToRat.toRat x - ToRat.toRat y) (.sub a b)
    | _, _ => .sub a b

/-- `times(a, b)`: a factor `0` is `0`, a factor `1` drops, two constants multiply where
the product is exact. -/
def ExprData.timesFloat (a b : ExprData 𝕋) : ExprData 𝕋 :=
  if a.isConstOf zero || b.isConstOf zero then .const zero
  else if a.isConstOf one then b
  else if b.isConstOf one then a
  else match a.constValue, b.constValue with
    | some x, some y => .foldFloat (mulUp x y) (ToRat.toRat x * ToRat.toRat y) (.mul a b)
    | _, _ => .mul a b

/-- `rdivide(a, b)`: `a / 0` raises, `0 / b` is `0`, `a / 1` is `a`. -/
def ExprData.rdivideFloat (a b : ExprData 𝕋) : Except String (ExprData 𝕋) :=
  if b.isConstOf zero then throw "out_of_domain: an expression divides by the constant 0"
  else if a.isConstOf zero then pure (.const zero)
  else if b.isConstOf one then pure a
  else pure (.div a b)

/-- `-a`: a constant is negated. -/
def ExprData.negFloat (a : ExprData 𝕋) : ExprData 𝕋 :=
  match a.constValue with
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

/-- The integer that a real exponent is taken as, `p == std::round(p) && std::abs(p) < 1e9`. -/
def exprPowerInt (p : 𝕋) : Option Int :=
  let q := ToRat.toRat p
  if q.den = 1 ∧ |q.num| < 1000000000 then some q.num else none

/-- `pow(a, p)`: an integer below `1e9` is the integer power. -/
def ExprData.powRealFloat (a : ExprData 𝕋) (p : 𝕋) : ExprData 𝕋 :=
  match exprPowerInt p with
  | some n => a.powIntFloat n
  | none => .rpow a p

/-- The derivative of a real power by its base, without the exponent's factor: `a^(p-1)`, or
`a^p / a` where `p - 1` is no number of the scalar. -/
def ExprData.powDiffFloat (a : ExprData 𝕋) (p : 𝕋) : ExprData 𝕋 :=
  let q := addUp p (FloatOps.neg one)
  if ToRat.toRat q = ToRat.toRat p - 1 then a.powRealFloat q else .div (.rpow a p) a

/-- The exponent `n` as a scalar, `double(n)`; `diffFloat` checks that it is exact. -/
def exprIntFloat (n : Int) : 𝕋 := step_int n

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
  -- 3. n a^(n-1) da, `n` exact in binary64, and p a^(p-1) da
  | .pow a n => do
    let da ← a.diffFloat i
    let c : 𝕋 := exprIntFloat n
    if ToRat.toRat c = n then
      pure (((ExprData.const c).timesFloat (a.powIntFloat (n - 1))).timesFloat da)
    else throw "unsupported: the scalar does not hold the exponent"
  | .rpow a p => do
    pure (((ExprData.const p).timesFloat (a.powDiffFloat p)).timesFloat (← a.diffFloat i))
  | .fn f a => do
    let da ← a.diffFloat i
    let o : ExprData 𝕋 := .const one
    let sq := a.powIntFloat 2
    let root := fun e : ExprData 𝕋 => e.powRealFloat (half one)
    let inner ← match f with
      | .sin => pure (ExprData.fn .cos a)
      | .cos => pure (ExprData.fn .sin a) -- negated after the product, below
      | .tan => pure (o.plusFloat ((ExprData.fn .tan a).powIntFloat 2))
      | .exp => pure (ExprData.fn .exp a)
      | .log => o.rdivideFloat a
      -- 4. the inverse trigonometric functions
      | .asin => o.rdivideFloat (root (o.minusFloat sq))
      | .acos => do pure (ExprData.negFloat (← o.rdivideFloat (root (o.minusFloat sq))))
      | .atan => o.rdivideFloat (sq.plusFloat o)
      -- 5. the hyperbolic functions and their inverses
      | .sinh => pure (ExprData.fn .cosh a)
      | .cosh => pure (ExprData.fn .sinh a)
      | .tanh => pure (o.minusFloat ((ExprData.fn .tanh a).powIntFloat 2))
      | .asinh => o.rdivideFloat (root (sq.plusFloat o))
      | .acosh => o.rdivideFloat ((root (a.minusFloat o)).timesFloat (root (a.plusFloat o)))
      | .atanh => do pure (ExprData.negFloat (← o.rdivideFloat (sq.minusFloat o)))
    -- 6. cos is -(sin(a) da), the others the factor times da
    match f with
    | .cos => pure (ExprData.negFloat (inner.timesFloat da))
    | _ => pure (inner.timesFloat da)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
