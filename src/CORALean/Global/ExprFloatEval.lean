module

public import CORALean.Global.ExprEval
public import CORALean.Global.ExprFloat

@[expose] public section

/-!
# CORA.cpp's constructors of an expression keep its value

At every point the sum, difference, product, quotient, negation and powers that CORA.cpp builds
have the real sum, difference, product, quotient, negation and power of the operands' values:
dropping a zero summand, a unit factor or a trivial power changes nothing, and two constants are
folded only where the scalar holds the exact result.

## Inputs
* `a` – first operand
* `b` – second operand
* `env` – value of every variable

## Hypotheses
* none

## Conclusion
* the sum built has the sum of the values, and so for the other constructors
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An expression that is the constant `v` has its value. -/
private lemma aux_isConstOf {v : 𝕋} {a : ExprData 𝕋} (h : a.isConstOf v = true) (env : ℕ → ℝ) :
    a.eval env = toReal v := by
  cases a <;> simp only [ExprData.isConstOf, Bool.and_eq_true, reduceCtorEq] at h
  exact le_antisymm (toReal_le_of_le h.1) (toReal_le_of_le h.2)

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] in
/-- An expression with a constant value is that constant. -/
private lemma aux_constValue {v : 𝕋} {a : ExprData 𝕋} (h : a.constValue = some v) :
    a = .const v := by
  cases a <;> simp_all [ExprData.constValue]

variable [ToRat 𝕋]

/-- A fold has the value of the node it replaces. -/
private lemma aux_fold {v : 𝕋} {q : ℚ} {e : ExprData 𝕋} {env : ℕ → ℝ}
    (h : e.eval env = q) : -- --- CONCL ---
    (ExprData.foldFloat v q e).eval env = e.eval env := by -- --- PROOF ---
  unfold ExprData.foldFloat
  split_ifs with hv
  · rw [h, ← hv, ToRat.toReal_toRat]
    rfl
  · rfl


-- =======================================  MAIN THEOREM  ======================================= --

/-- The sum of two expressions has the sum of the values. -/
theorem ExprData.eval_plusFloat (a b : ExprData 𝕋) (env : ℕ → ℝ) : -- --- CONCL ---
    (a.plusFloat b).eval env = a.eval env + b.eval env := by -- --- PROOF ---
  unfold ExprData.plusFloat
  split_ifs with h1 h2
  · rw [aux_isConstOf h1, toReal_zero, zero_add]
  · rw [aux_isConstOf h2, toReal_zero, add_zero]
  · split
    · rename_i x y hx hy
      rw [aux_constValue hx, aux_constValue hy]
      exact aux_fold (by simp only [ExprData.eval, Rat.cast_add, ToRat.toReal_toRat])
    · rfl

/-- The difference of two expressions has the difference of the values. -/
theorem ExprData.eval_minusFloat (a b : ExprData 𝕋) (env : ℕ → ℝ) : -- --- CONCL ---
    (a.minusFloat b).eval env = a.eval env - b.eval env := by -- --- PROOF ---
  unfold ExprData.minusFloat
  split_ifs with h1
  · rw [aux_isConstOf h1, toReal_zero, sub_zero]
  · split
    · rename_i x y hx hy
      rw [aux_constValue hx, aux_constValue hy]
      exact aux_fold (by simp only [ExprData.eval, Rat.cast_sub, ToRat.toReal_toRat])
    · rfl

/-- The product of two expressions has the product of the values. -/
theorem ExprData.eval_timesFloat (a b : ExprData 𝕋) (env : ℕ → ℝ) : -- --- CONCL ---
    (a.timesFloat b).eval env = a.eval env * b.eval env := by -- --- PROOF ---
  unfold ExprData.timesFloat
  split_ifs with h1 h2 h3
  · rcases Bool.or_eq_true _ _ ▸ h1 with h1 | h1 <;>
      simp [ExprData.eval, aux_isConstOf h1, toReal_zero]
  · rw [aux_isConstOf h2, toReal_one, one_mul]
  · rw [aux_isConstOf h3, toReal_one, mul_one]
  · split
    · rename_i x y hx hy
      rw [aux_constValue hx, aux_constValue hy]
      exact aux_fold (by simp only [ExprData.eval, Rat.cast_mul, ToRat.toReal_toRat])
    · rfl

omit [ToRat 𝕋] in
/-- The quotient of two expressions has the quotient of the values. -/
theorem ExprData.eval_rdivideFloat {a b g : ExprData 𝕋} (h : a.rdivideFloat b = .ok g)
    (env : ℕ → ℝ) : -- --- CONCL ---
    g.eval env = a.eval env / b.eval env := by -- --- PROOF ---
  unfold ExprData.rdivideFloat at h
  split_ifs at h with h1 h2 h3
  · obtain rfl := Except.ok.inj h
    rw [aux_isConstOf h2, toReal_zero, zero_div]
    exact toReal_zero
  · obtain rfl := Except.ok.inj h
    rw [aux_isConstOf h3, toReal_one, div_one]
  · obtain rfl := Except.ok.inj h
    rfl

omit [ToRat 𝕋] in
/-- The negation of an expression has the negated value. -/
theorem ExprData.eval_negFloat (a : ExprData 𝕋) (env : ℕ → ℝ) : -- --- CONCL ---
    a.negFloat.eval env = -a.eval env := by -- --- PROOF ---
  unfold ExprData.negFloat
  split
  · rename_i x hx
    rw [aux_constValue hx]
    exact toReal_neg x
  · rfl

omit [ToRat 𝕋] in
/-- The integer power of an expression has the power of the value. -/
theorem ExprData.eval_powIntFloat (a : ExprData 𝕋) (n : ℤ) (env : ℕ → ℝ) : -- --- CONCL ---
    (a.powIntFloat n).eval env = a.eval env ^ n := by -- --- PROOF ---
  unfold ExprData.powIntFloat
  split_ifs with h0 h1
  · rw [h0, zpow_zero]
    exact toReal_one
  · rw [h1, zpow_one]
  · rfl

/-- The real power of an expression has the power of the value. -/
theorem ExprData.eval_powRealFloat (a : ExprData 𝕋) (p : 𝕋) (env : ℕ → ℝ) : -- --- CONCL ---
    (a.powRealFloat p).eval env = a.eval env ^ toReal p := by -- --- PROOF ---
  unfold ExprData.powRealFloat
  split
  · rename_i n hn
    unfold exprPowerInt at hn
    dsimp only at hn
    split_ifs at hn with h
    obtain rfl := Option.some.inj hn
    rw [eval_powIntFloat, ← ToRat.toReal_toRat]
    conv_rhs => rw [← Rat.coe_int_num_of_den_eq_one h.1]
    rw [Rat.cast_intCast, Real.rpow_intCast]
  · rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
