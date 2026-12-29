module

public import CORALean.Global.ExprFloat

@[expose] public section

/-!
# Two expressions that are written the same

CORA.cpp's `priv_same` compares the texts of two expressions. The text writes a chain of sums,
differences, products and quotients without parentheses, so trees that differ only in how such a
chain is bracketed have one text. `ExprData.reassoc` is the tree that the text denotes, the
chain bracketed from the left, and `ExprData.sameText` compares these trees.

## Inputs
* `a` – first expression
* `b` – second expression

## Output
* whether the two are written the same
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


/-- `a + b` with the sum or difference `b` bracketed from the left. -/
def ExprData.addLeft (a : ExprData 𝕋) : ExprData 𝕋 → ExprData 𝕋
  | .add b c => .add (ExprData.addLeft a b) c
  | .sub b c => .sub (ExprData.addLeft a b) c
  | b => .add a b

/-- `a * b` with the product or quotient `b` bracketed from the left. -/
def ExprData.mulLeft (a : ExprData 𝕋) : ExprData 𝕋 → ExprData 𝕋
  | .mul b c => .mul (ExprData.mulLeft a b) c
  | .div b c => .div (ExprData.mulLeft a b) c
  | b => .mul a b

/-- The tree that the text of `e` denotes. -/
def ExprData.reassoc : ExprData 𝕋 → ExprData 𝕋
  | .add a b => ExprData.addLeft a.reassoc b.reassoc
  | .mul a b => ExprData.mulLeft a.reassoc b.reassoc
  | .sub a b => .sub a.reassoc b.reassoc
  | .div a b => .div a.reassoc b.reassoc
  | .neg a => .neg a.reassoc
  | .pow a n => .pow a.reassoc n
  | .rpow a p => .rpow a.reassoc p
  | .fn f a => .fn f a.reassoc
  | e => e

/-- The same tree, the constants of equal value. -/
def ExprData.equalFloat : ExprData 𝕋 → ExprData 𝕋 → Bool
  | .const v, .const w => le v w && le w v
  | .var i, .var j => i == j
  | .add a b, .add c d | .sub a b, .sub c d | .mul a b, .mul c d | .div a b, .div c d =>
    a.equalFloat c && b.equalFloat d
  | .neg a, .neg c => a.equalFloat c
  | .pow a n, .pow c m => a.equalFloat c && n == m
  | .rpow a p, .rpow c q => a.equalFloat c && (le p q && le q p)
  | .fn f a, .fn g c => f == g && a.equalFloat c
  | _, _ => false


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `priv_same`: the two expressions are written the same. -/
def ExprData.sameText (a b : ExprData 𝕋) : Bool := a.reassoc.equalFloat b.reassoc

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
