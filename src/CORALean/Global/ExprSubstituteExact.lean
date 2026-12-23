module

public import CORALean.Global.ExprSubstituteFloat

@[expose] public section

/-!
# Whether a substitution folds exactly

`ExprData.substituteFloat` adds, subtracts and multiplies constants that meet, in the rounding of
the scalar. `ExprData.substituteExact` repeats the walk and tests in ℚ that none of these results
is rounded, and that a real exponent taken as an integer is that integer. Where it holds the new
expression is the old one at the values of the variables, as a real function
(`ExprData.eval_substituteFloat`).

## Inputs
* `op` – exact operation of a node
* `fold` – its rounding in the scalar
* `a` – first operand
* `b` – second operand

## Output
* `true` if every fold of the substitution is exact; `false` too where the substitution raises
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether the constants of two operands, if both are, meet the exact operation `op` in `fold`. -/
def ExprData.foldExact (op : ℚ → ℚ → ℚ) (fold : 𝕋 → 𝕋 → 𝕋) (a b : ExprData 𝕋) : Bool :=
  match a.constValue, b.constValue with
  | some x, some y => ToRat.toRat (fold x y) = op (ToRat.toRat x) (ToRat.toRat y)
  | _, _ => true

/-- Whether `substituteFloat values` rounds nothing. -/
def ExprData.substituteExact (values : List (ExprData 𝕋)) (f : ExprData 𝕋) : Bool :=
  -- the substituted operands of a node, tested by `test`
  let both := fun (a b : ExprData 𝕋) (test : ExprData 𝕋 → ExprData 𝕋 → Bool) =>
    match a.substituteFloat values, b.substituteFloat values with
    | .ok a, .ok b => test a b
    | _, _ => false
  match f with
  | .const _ => true
  | .var _ => true
  | .add a b => a.substituteExact values && b.substituteExact values &&
      both a b (foldExact (· + ·) addUp)
  | .sub a b => a.substituteExact values && b.substituteExact values &&
      both a b (foldExact (· - ·) fun x y => addUp x (FloatOps.neg y))
  | .mul a b => a.substituteExact values && b.substituteExact values &&
      both a b (foldExact (· * ·) mulUp)
  | .div a b => a.substituteExact values && b.substituteExact values
  | .neg a | .pow a _ | .fn _ a => a.substituteExact values
  | .rpow a p => a.substituteExact values && match exprPowerInt p with
    | some n => ToRat.toRat p = n
    | none => true

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
