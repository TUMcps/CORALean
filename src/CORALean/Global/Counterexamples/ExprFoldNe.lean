module

public import CORALean.Global.ExprEval
public import CORALean.Global.Float.Instances.IEEE.Instances

@[expose] public section

/-!
# A rounded fold changes the expression

CORA.cpp's constructors of `Expr` replaced two constants that meet by their rounded sum, difference
or product. In binary64 the derivative of `(x · c) · c`, `c = 1 + 2⁻⁵²`, is then the constant
`c · c` rounded, not `c²`, and every enclosure taken of the tree misses the derivative.
`ExprData.timesFloat` folds only an exact product, and keeps the node else
(`ExprData.eval_timesFloat`).

## Inputs
* `env` – value of every variable

## Hypotheses
* none

## Conclusion
* the folded product has another value than the product
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic


-- =======================================  MAIN THEOREM  ======================================= --

theorem ExprData.eval_fold_ne (env : ℕ → ℝ) : -- --- CONCL ---
    let c : IEEE .binary64 := ⟨2 ^ 52 + 1, -52⟩
    (ExprData.const (mulUp c c)).eval env ≠
      (ExprData.mul (.const c) (.const c)).eval env := by -- --- PROOF ---
  intro c h
  -- the value of a stored number
  have hread : ∀ y : IEEE .binary64, toReal y = (y.mantissa : ℝ) * ((2 : ℚ) ^ y.exponent : ℚ) :=
    fun _ => rfl
  -- the product rounded up is `1 + 3 · 2⁻⁵²`, not `(1 + 2⁻⁵²)²`
  have hs : Nat.log2 20282409603651679431146506027009 = 104 :=
    (Nat.log2_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  have hm : mulUp c c = ⟨4503599627370499, -52⟩ := by
    show IEEE.roundUp _ = _
    norm_num [IEEE.roundUp, IEEE.gridShift, Dyadic.shift, Dyadic.exactMul, IEEE.toDyadic,
      IEEEFormat.binary64, IEEEFormat.qmin, hs, c]
  simp only [ExprData.eval, hread, hm, c] at h
  norm_num at h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
