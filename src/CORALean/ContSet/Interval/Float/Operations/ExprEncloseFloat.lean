module

public import CORALean.Global.ExprEvalFloat
public import CORALean.Global.Float.PiBinary64
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.Log
public import CORALean.ContSet.Interval.Float.Operations.Asin
public import CORALean.ContSet.Interval.Float.Operations.Acos
public import CORALean.ContSet.Interval.Float.Operations.Atan
public import CORALean.ContSet.Interval.Float.Operations.Asinh
public import CORALean.ContSet.Interval.Float.Operations.Acosh

@[expose] public section

/-!
# CORA.cpp's range of a symbolic expression over a box

CORA.cpp's `Evaluator` on ranges (`priv_evaluator.h`, `priv_apply.cpp`): a product or quotient
with a constant scales the range; CORA.cpp's sum, difference and four products; the quotient by
the reciprocal range, raising where the divisor holds 0 (`priv_div`); the even power dips to 0
(`priv_pow`); sin and cos move an end to ±1 where a peak lies inside (`priv_trig`,
`priv_has_peak`); tan raises at a pole (`priv_tan`); the root of the ends (`priv_rpow`); the other
functions are the interval functions of order 20. The machine's `pow` and atanh are refused.

## Inputs
* `X` – the ranges of the variables

## Output
* the range, or the error CORA.cpp raises (a refusal starts with `unsupported`)
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]

namespace ExprEncloseFloat


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The machine's elementary functions, or a refusal. -/
@[step_of _root_.CORALean.ExprData.encloseFloat]
def step_elem : Except String (ElemOverride 𝕋) :=
  match elemOverride (𝕋 := 𝕋) with
  | some e => pure e
  | none => throw "unsupported: the scalar has no machine elementary functions"


/-- The machine's square root, or a refusal. -/
@[step_of _root_.CORALean.ExprData.encloseFloat]
def step_sqrt (a : 𝕋) : Except String 𝕋 :=
  match sqrtUpOverride (𝕋 := 𝕋) with
  | some r => pure (r 20 a)
  | none => throw "unsupported: the scalar has no machine square root"


/-- The tensor's `maximum`, `a > b ? a : b`, NaN if `a` is. -/
@[step_of _root_.CORALean.ExprData.encloseFloat]
def step_max (a b : 𝕋) : 𝕋 := if !(le a a) then a else if ltStrict b a then a else b


/-- The tensor's `minimum`, `a < b ? a : b`, NaN if `a` is. -/
@[step_of _root_.CORALean.ExprData.encloseFloat]
def step_min (a b : 𝕋) : 𝕋 := if !(le a a) then a else if ltStrict a b then a else b


/-- The range scaled by `s`: the ends swap for a negative `s`. -/
@[step_of _root_.CORALean.ExprData.encloseFloat]
def step_scale (a : 𝕋 × 𝕋) (s : 𝕋) : 𝕋 × 𝕋 :=
  if le zero s then (mulUp a.1 s, mulUp a.2 s) else (mulUp a.2 s, mulUp a.1 s)


/-- The product of two ranges, the least and the greatest of the four products. -/
@[step_of _root_.CORALean.ExprData.encloseFloat]
def step_mulRange (a b : 𝕋 × 𝕋) : 𝕋 × 𝕋 :=
  let p0 := mulUp a.1 b.1
  let p1 := mulUp a.1 b.2
  let p2 := mulUp a.2 b.1
  let p3 := mulUp a.2 b.2
  (step_min (step_min p0 p1) (step_min p2 p3), step_max (step_max p0 p1) (step_max p2 p3))


/-- `priv_div`: the product with `[1/hi, 1/lo]`; a divisor range that holds 0 raises. -/
@[step_of _root_.CORALean.ExprData.encloseFloat]
def step_divRange (a b : 𝕋 × 𝕋) : Except String (𝕋 × 𝕋) :=
  if le b.1 zero && le zero b.2 then
    throw "out_of_domain: an expression divides by a range that contains 0"
  else pure (step_mulRange a (divUp one b.2, divUp one b.1))


/-- `priv_pow`: the reciprocal for `n < 0`, `1` for `n = 0`, monotone for an odd `n`, and an even
`n` dips to 0 where the range holds 0. -/
@[step_of _root_.CORALean.ExprData.encloseFloat]
def step_powRange (a : 𝕋 × 𝕋) (n : Int) : Except String (𝕋 × 𝕋) :=
  let pos := n.natAbs
  let p := exprPowerFloat a.1 pos
  let q := exprPowerFloat a.2 pos
  let r : 𝕋 × 𝕋 :=
    if pos = 0 then (one, one)
    else if pos % 2 = 1 then (p, q)
    else (if le a.1 zero && le zero a.2 then zero else step_min p q, step_max p q)
  if n < 0 then step_divRange (one, one) r else pure r


/-- `priv_has_peak`: `ceil((lo - c) / 2π) <= floor((hi - c) / 2π)`. -/
@[step_of _root_.CORALean.ExprData.encloseFloat]
def step_hasPeak (lo hi c : 𝕋) : Bool :=
  let twoPi := addUp (piBinary64 (𝕋 := 𝕋)) piBinary64
  let x := divUp (addUp lo (FloatOps.neg c)) twoPi
  let y := divUp (addUp hi (FloatOps.neg c)) twoPi
  le (FloatOps.neg (exprFloorFloat (FloatOps.neg x))) (exprFloorFloat y)


/-- `priv_trig`: sin (or cos) at the ends, `-1` where a minimum and `+1` where a maximum lies
inside, a range of width `2π` or more both. -/
@[step_of _root_.CORALean.ExprData.encloseFloat]
def step_trigRange (E : ElemOverride 𝕋) (a : 𝕋 × 𝕋) (cosine : Bool) : 𝕋 × 𝕋 :=
  let pi := piBinary64 (𝕋 := 𝕋)
  let phase := if cosine then half pi else zero
  let l := addUp a.1 phase
  let h := addUp a.2 phase
  let wide := le (addUp pi pi) (addUp h (FloatOps.neg l))
  let top := wide || step_hasPeak l h (half pi)
  let bottom := wide || step_hasPeak l h (FloatOps.neg (half pi))
  let flag := fun (b : Bool) => if b then (one : 𝕋) else zero
  let va := if cosine then E.cos a.1 else E.sin a.1
  let vb := if cosine then E.cos a.2 else E.sin a.2
  (addUp (mulUp (step_min va vb) (flag !bottom)) (FloatOps.neg (flag bottom)),
    addUp (mulUp (step_max va vb) (flag !top)) (flag top))


/-- `priv_tan`: tan at the ends; a range that holds a pole or is as wide as `π` raises. -/
@[step_of _root_.CORALean.ExprData.encloseFloat]
def step_tanRange (E : ElemOverride 𝕋) (a : 𝕋 × 𝕋) : Except String (𝕋 × 𝕋) :=
  let pi := piBinary64 (𝕋 := 𝕋)
  let wide := !(ltStrict (addUp a.2 (FloatOps.neg a.1)) pi)
  if step_hasPeak (addUp a.1 a.1) (addUp a.2 a.2) pi || wide then
    throw "out_of_domain: an expression takes tan of a range that holds a pole"
  else pure (E.tan a.1, E.tan a.2)


/-- An interval function of the range, at one coordinate. -/
@[step_of _root_.CORALean.ExprData.encloseFloat]
def step_interval (f : Interval (Vec 𝕋 1) → Interval (Vec 𝕋 1)) (a : 𝕋 × 𝕋) : 𝕋 × 𝕋 :=
  let R := f ⟨fun _ => a.1, fun _ => a.2⟩
  (R.inf 0, R.sup 0)


/-- `priv_rpow`: the base must be positive (or nonnegative for `p > 0`); the root of the ends for
`p = 1/2`; another exponent is the machine's `pow`, refused. -/
@[step_of _root_.CORALean.ExprData.encloseFloat]
def step_rpowRange (a : 𝕋 × 𝕋) (p : 𝕋) : Except String (𝕋 × 𝕋) := do
  if !(ltStrict zero a.1 || (ltStrict zero p && le zero a.1)) then
    throw "out_of_domain: an expression takes a real power of a range that is not positive"
  if le p (half one) && le (half one) p then pure (← step_sqrt a.1, ← step_sqrt a.2)
  else throw "unsupported: the real power of a range (std::pow)"


/-- The range of an elementary function of the range `a`. -/
@[step_of _root_.CORALean.ExprData.encloseFloat]
def step_fnRange (f : ExprFn) (a : 𝕋 × 𝕋) : Except String (𝕋 × 𝕋) := do
  let E ← step_elem
  match f with
  | .sin => pure (step_trigRange E a false)
  | .cos => pure (step_trigRange E a true)
  | .tan => step_tanRange E a
  | .exp => pure (E.exp a.1, E.exp a.2)
  | .log => pure (step_interval (Interval.log 20 20) a)
  | .asin => pure (step_interval (Interval.asin 20 20) a)
  | .acos => pure (step_interval (Interval.acos 20 20) a)
  | .atan => pure (step_interval (Interval.atan 20 20) a)
  | .sinh => pure (step_interval (Interval.sinh 20) a)
  | .cosh => pure (step_interval (Interval.cosh 20) a)
  | .tanh => pure (step_interval (Interval.tanh 20) a)
  | .asinh => pure (step_interval (Interval.asinh 20 20) a)
  | .acosh => pure (step_interval (Interval.acosh 20 20) a)
  | .atanh => throw "unsupported: atanh of a range"


end ExprEncloseFloat

open ExprEncloseFloat


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `Evaluator<Range>` over the box `X`: the range of the expression. -/
def _root_.CORALean.ExprData.encloseFloat (X : Array (𝕋 × 𝕋)) : ExprData 𝕋 → Except String (𝕋 × 𝕋)
  | .const v => pure (v, v)
  | .var i => if h : i < X.size then pure X[i]
    else throw "wrong_value: the expression uses a variable the point does not have"
  -- 1. a product or quotient with a constant scales the other operand
  | .mul a (.const s) => do pure (step_scale (← a.encloseFloat X) s)
  | .mul (.const s) b => do pure (step_scale (← b.encloseFloat X) s)
  | .div a (.const s) => do
    if le s zero && le zero s then step_divRange (← a.encloseFloat X) (s, s)
    else pure (step_scale (← a.encloseFloat X) (divUp one s))
  -- 2. the operations of the node, applied to its operand ranges
  | .add a b => do
    let (al, ah) ← a.encloseFloat X
    let (bl, bh) ← b.encloseFloat X
    pure (addUp al bl, addUp ah bh)
  | .sub a b => do
    let (al, ah) ← a.encloseFloat X
    let (bl, bh) ← b.encloseFloat X
    pure (addUp al (FloatOps.neg bh), addUp ah (FloatOps.neg bl))
  | .mul a b => do pure (step_mulRange (← a.encloseFloat X) (← b.encloseFloat X))
  | .div a b => do step_divRange (← a.encloseFloat X) (← b.encloseFloat X)
  | .neg a => do
    let (al, ah) ← a.encloseFloat X
    pure (mulUp ah (FloatOps.neg one), mulUp al (FloatOps.neg one))
  | .pow a n => do step_powRange (← a.encloseFloat X) n
  | .rpow a p => do step_rpowRange (← a.encloseFloat X) p
  | .fn f a => do step_fnRange f (← a.encloseFloat X)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
