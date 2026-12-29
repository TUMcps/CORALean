module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.Float.Interfaces
public import CORALean.Global.SpaceExData

@[expose] public section

/-!
# The coefficients of an affine expression

CORA.cpp's `priv_affine`: an expression that is a sum of variables times numbers and a number is
split into the coefficient of every variable and the constant. A number is any term without
variables, evaluated on the way. The terms are collected in the order of the tree; a variable whose
coefficient is `0` in the end is none. An expression that is not affine as written has no split;
`x*y - x*y` is one of these.

## Inputs
* `elem` – value of an elementary function
* `e` – expression

## Output
* the coefficients per variable, ascending by the variable, and the constant; `none` if `e` is not
  affine as written; an error for a power of numbers, which is left out
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


/-- Adds `s` to the coefficient of the variable `i`, the list staying ascending. -/
def ExprData.addTerm (i : ℕ) (s : 𝕋) : List (ℕ × 𝕋) → List (ℕ × 𝕋)
  | [] => [(i, addUp zero s)]
  | (j, t) :: rest =>
    if i < j then (i, addUp zero s) :: (j, t) :: rest
    else if i = j then (j, addUp t s) :: rest
    else (j, t) :: addTerm i s rest

/-- The value of an expression without variables; `none` if it has some. -/
def ExprData.numberFloat (elem : ExprFn → 𝕋 → Except String 𝕋) :
    ExprData 𝕋 → Except String (Option 𝕋)
  | .const v => pure (some v)
  | .var _ => pure none
  | .add a b => do
    let some x ← a.numberFloat elem | pure none
    let some y ← b.numberFloat elem | pure none
    pure (some (addUp x y))
  | .sub a b => do
    let some x ← a.numberFloat elem | pure none
    let some y ← b.numberFloat elem | pure none
    pure (some (addUp x (FloatOps.neg y)))
  | .mul a b => do
    let some x ← a.numberFloat elem | pure none
    let some y ← b.numberFloat elem | pure none
    pure (some (mulUp x y))
  | .div a b => do
    let some x ← a.numberFloat elem | pure none
    let some y ← b.numberFloat elem | pure none
    pure (some (divUp x y))
  | .neg a => do
    let some x ← a.numberFloat elem | pure none
    pure (some (FloatOps.neg x))
  | .pow a _ => do
    let some _ ← a.numberFloat elem | pure none
    throw "unsupported: a power of numbers (std::pow)"
  | .rpow a _ => do
    let some _ ← a.numberFloat elem | pure none
    throw "unsupported: a power of numbers (std::pow)"
  | .fn f a => do
    let some x ← a.numberFloat elem | pure none
    pure (some (← elem f x))

/-- The number `e` times `scale`, added to the constant; `none` if `e` has variables. -/
def ExprData.addNumber (elem : ExprFn → 𝕋 → Except String 𝕋) (e : ExprData 𝕋) (scale : 𝕋)
    (out : ExprData.Split 𝕋) : Except String (Option (ExprData.Split 𝕋)) := do
  let some x ← e.numberFloat elem | pure none
  pure (some (out.1, addUp out.2 (mulUp scale x)))

/-- Adds `scale * e` to `out`; `none` if `e` is not affine as written. -/
def ExprData.addAffineFloat (elem : ExprFn → 𝕋 → Except String 𝕋) :
    ExprData 𝕋 → 𝕋 → ExprData.Split 𝕋 → Except String (Option (ExprData.Split 𝕋))
  | .var i, scale, out => pure (some (ExprData.addTerm i scale out.1, out.2))
  | .add a b, scale, out => do
    let some out ← a.addAffineFloat elem scale out | pure none
    b.addAffineFloat elem scale out
  | .sub a b, scale, out => do
    let some out ← a.addAffineFloat elem scale out | pure none
    b.addAffineFloat elem (FloatOps.neg scale) out
  | .neg a, scale, out => a.addAffineFloat elem (FloatOps.neg scale) out
  -- a product or a quotient with a number scales the other operand
  | .mul a b, scale, out => do
    if let some x ← a.numberFloat elem then
      b.addAffineFloat elem (mulUp scale x) out
    else if let some y ← b.numberFloat elem then
      a.addAffineFloat elem (mulUp scale y) out
    else pure none
  | .div a b, scale, out => do
    let some y ← b.numberFloat elem | pure none
    a.addAffineFloat elem (divUp scale y) out
  -- any other term has to be a number as a whole
  | .const v, scale, out => ExprData.addNumber elem (.const v) scale out
  | .pow a n, scale, out => ExprData.addNumber elem (.pow a n) scale out
  | .rpow a p, scale, out => ExprData.addNumber elem (.rpow a p) scale out
  | .fn f a, scale, out => ExprData.addNumber elem (.fn f a) scale out


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `priv_affine`: the split of `e`, the variables with coefficient `0` dropped. -/
def ExprData.affineFloat (elem : ExprFn → 𝕋 → Except String 𝕋) (e : ExprData 𝕋) :
    Except String (Option (ExprData.Split 𝕋)) := do
  let some out ← e.addAffineFloat elem one ([], zero) | pure none
  pure (some (out.1.filter fun p => !(le p.2 zero && le zero p.2), out.2))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
