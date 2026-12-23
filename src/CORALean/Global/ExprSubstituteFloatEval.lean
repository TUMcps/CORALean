module

public import CORALean.Global.ExprEval
public import CORALean.Global.ExprSubstituteExact

@[expose] public section

/-!
# A substitution is the composition

Where no fold of `ExprData.substituteFloat` rounds (`ExprData.substituteExact`), the expression it
returns has at every point the value of the old one at the values of the replacing expressions.
Dropping a zero summand, a unit factor or a trivial power changes no value.

## Inputs
* `values` – the expression of each variable
* `f` – expression
* `g` – the expression after the substitution
* `env` – value of every new variable

## Hypotheses
* `hf` – the substitution returns `g`
* `hexact` – the substitution folds exactly

## Conclusion
* the value of `g` is that of `f` at the values of `values`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- An expression that is the constant `v` has its value. -/
private lemma aux_isConstOf {v : 𝕋} {a : ExprData 𝕋} (h : a.isConstOf v = true) (env : ℕ → ℝ) :
    a.eval env = toReal v := by
  cases a <;> simp only [ExprData.isConstOf, Bool.and_eq_true, reduceCtorEq] at h
  exact le_antisymm (toReal_le_of_le h.1) (toReal_le_of_le h.2)

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] in
/-- An expression with a constant value is that constant. -/
private lemma aux_constValue {v : 𝕋} {a : ExprData 𝕋} (h : a.constValue = some v) :
    a = .const v := by
  cases a <;> simp_all [ExprData.constValue]

/-- An exact fold, read over the reals. -/
private lemma aux_fold {op : ℚ → ℚ → ℚ} {fold : 𝕋 → 𝕋 → 𝕋} {a b : ExprData 𝕋} {x y : 𝕋}
    (h : ExprData.foldExact op fold a b = true) (ha : a.constValue = some x)
    (hb : b.constValue = some y) :
    toReal (fold x y) = (op (ToRat.toRat x) (ToRat.toRat y) : ℚ) := by
  simp only [ExprData.foldExact, ha, hb, decide_eq_true_eq] at h
  rw [← ToRat.toReal_toRat, h]

/-- The sum of two expressions has the sum of the values. -/
private lemma aux_plus {a b : ExprData 𝕋}
    (h : ExprData.foldExact (· + ·) FloatOps.addUp a b = true) (env : ℕ → ℝ) : -- --- CONCL ---
    (a.plusFloat b).eval env = a.eval env + b.eval env := by -- --- PROOF ---
  unfold ExprData.plusFloat
  split_ifs with h1 h2
  · rw [aux_isConstOf h1, toReal_zero, zero_add]
  · rw [aux_isConstOf h2, toReal_zero, add_zero]
  · split
    · rename_i x y hx hy
      have := aux_fold h hx hy
      rw [aux_constValue hx, aux_constValue hy]
      simp only [ExprData.eval, this, Rat.cast_add, ToRat.toReal_toRat]
    · rfl

/-- The difference of two expressions has the difference of the values. -/
private lemma aux_minus {a b : ExprData 𝕋} (h : ExprData.foldExact (· - ·)
      (fun x y => FloatOps.addUp x (FloatOps.neg y)) a b = true) (env : ℕ → ℝ) : -- --- CONCL ---
    (a.minusFloat b).eval env = a.eval env - b.eval env := by -- --- PROOF ---
  unfold ExprData.minusFloat
  split_ifs with h1
  · rw [aux_isConstOf h1, toReal_zero, sub_zero]
  · split
    · rename_i x y hx hy
      have := aux_fold h hx hy
      rw [aux_constValue hx, aux_constValue hy]
      simp only [ExprData.eval, this, Rat.cast_sub, ToRat.toReal_toRat]
    · rfl

/-- The product of two expressions has the product of the values. -/
private lemma aux_times {a b : ExprData 𝕋}
    (h : ExprData.foldExact (· * ·) FloatOps.mulUp a b = true) (env : ℕ → ℝ) : -- --- CONCL ---
    (a.timesFloat b).eval env = a.eval env * b.eval env := by -- --- PROOF ---
  unfold ExprData.timesFloat
  split_ifs with h1 h2 h3
  · rcases Bool.or_eq_true _ _ ▸ h1 with h1 | h1 <;>
      simp [ExprData.eval, aux_isConstOf h1, toReal_zero]
  · rw [aux_isConstOf h2, toReal_one, one_mul]
  · rw [aux_isConstOf h3, toReal_one, mul_one]
  · split
    · rename_i x y hx hy
      have := aux_fold h hx hy
      rw [aux_constValue hx, aux_constValue hy]
      simp only [ExprData.eval, this, Rat.cast_mul, ToRat.toReal_toRat]
    · rfl

omit [ToRat 𝕋] in
/-- The quotient of two expressions has the quotient of the values. -/
private lemma aux_rdivide {a b g : ExprData 𝕋} (h : a.rdivideFloat b = .ok g) (env : ℕ → ℝ)
    : -- --- CONCL ---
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
private lemma aux_neg (a : ExprData 𝕋) (env : ℕ → ℝ) : -- --- CONCL ---
    a.negFloat.eval env = -a.eval env := by -- --- PROOF ---
  unfold ExprData.negFloat
  split
  · rename_i x hx
    rw [aux_constValue hx]
    exact toReal_neg x
  · rfl

omit [ToRat 𝕋] in
/-- The integer power of an expression has the power of the value. -/
private lemma aux_pow (a : ExprData 𝕋) (n : ℤ) (env : ℕ → ℝ) : -- --- CONCL ---
    (a.powIntFloat n).eval env = a.eval env ^ n := by -- --- PROOF ---
  unfold ExprData.powIntFloat
  split_ifs with h0 h1
  · rw [h0, zpow_zero]
    exact toReal_one
  · rw [h1, zpow_one]
  · rfl

/-- The real power of an expression has the power of the value. -/
private lemma aux_rpow {a g : ExprData 𝕋} {p : 𝕋} (h : a.powRealFloat p = .ok g)
    (hp : ∀ n ∈ exprPowerInt p, ToRat.toRat p = (n : ℚ)) (env : ℕ → ℝ) : -- --- CONCL ---
    g.eval env = a.eval env ^ toReal p := by -- --- PROOF ---
  unfold ExprData.powRealFloat at h
  split at h
  · rename_i n hn
    obtain rfl := Except.ok.inj h
    rw [aux_pow, ← ToRat.toReal_toRat, hp n hn, Rat.cast_intCast, Real.rpow_intCast]
  · split_ifs at h
    obtain rfl := Except.ok.inj h
    rfl


-- =======================================  MAIN THEOREM  ======================================= --

theorem ExprData.eval_substituteFloat (values : List (ExprData 𝕋)) (f : ExprData 𝕋)
    {g : ExprData 𝕋} (hf : f.substituteFloat values = .ok g)
    (hexact : f.substituteExact values = true) (env : ℕ → ℝ) : -- --- CONCL ---
    g.eval env = f.eval fun i => (values[i]?).elim 0 (eval env) := by -- --- PROOF ---
  -- the operands of a node of two
  have two : ∀ {a b : ExprData 𝕋} {k : ExprData 𝕋 → ExprData 𝕋 → Except String (ExprData 𝕋)}
      {g : ExprData 𝕋}, ((a.substituteFloat values).bind fun x =>
        (b.substituteFloat values).bind fun y => k x y) = .ok g →
        ∃ x y, a.substituteFloat values = .ok x ∧ b.substituteFloat values = .ok y ∧
          k x y = .ok g := by
    intro a b k g h
    cases ha : a.substituteFloat values with
    | error e => rw [ha] at h; cases h
    | ok x =>
      cases hb : b.substituteFloat values with
      | error e => rw [ha, hb] at h; cases h
      | ok y => exact ⟨x, y, rfl, rfl, by rw [ha, hb] at h; exact h⟩
  -- the operand of a node of one
  have one : ∀ {a : ExprData 𝕋} {k : ExprData 𝕋 → Except String (ExprData 𝕋)} {g : ExprData 𝕋},
      ((a.substituteFloat values).bind k) = .ok g →
        ∃ x, a.substituteFloat values = .ok x ∧ k x = .ok g := by
    intro a k g h
    cases ha : a.substituteFloat values with
    | error e => rw [ha] at h; cases h
    | ok x => exact ⟨x, rfl, by rw [ha] at h; exact h⟩
  -- the leaves
  induction f generalizing g with
  | const v =>
    obtain rfl := Except.ok.inj hf
    rfl
  | var i =>
    simp only [substituteFloat] at hf
    split at hf
    · rename_i e he
      obtain rfl := Except.ok.inj hf
      simp [eval, he]
    · cases hf
  -- the nodes of two operands
  | add a b iha ihb =>
    obtain ⟨x, y, hx, hy, h⟩ := two (k := fun x y => .ok (x.plusFloat y)) hf
    obtain rfl := Except.ok.inj h
    simp only [substituteExact, hx, hy, Bool.and_eq_true] at hexact
    rw [aux_plus hexact.2, iha hx hexact.1.1, ihb hy hexact.1.2]
    rfl
  | sub a b iha ihb =>
    obtain ⟨x, y, hx, hy, h⟩ := two (k := fun x y => .ok (x.minusFloat y)) hf
    obtain rfl := Except.ok.inj h
    simp only [substituteExact, hx, hy, Bool.and_eq_true] at hexact
    rw [aux_minus hexact.2, iha hx hexact.1.1, ihb hy hexact.1.2]
    rfl
  | mul a b iha ihb =>
    obtain ⟨x, y, hx, hy, h⟩ := two (k := fun x y => .ok (x.timesFloat y)) hf
    obtain rfl := Except.ok.inj h
    simp only [substituteExact, hx, hy, Bool.and_eq_true] at hexact
    rw [aux_times hexact.2, iha hx hexact.1.1, ihb hy hexact.1.2]
    rfl
  -- a quotient may raise
  | div a b iha ihb =>
    obtain ⟨x, y, hx, hy, h⟩ := two (k := fun x y => x.rdivideFloat y) hf
    simp only [substituteExact, Bool.and_eq_true] at hexact
    rw [aux_rdivide h, iha hx hexact.1, ihb hy hexact.2]
    rfl
  -- the nodes of one operand
  | neg a iha =>
    obtain ⟨x, hx, h⟩ := one (k := fun x => .ok x.negFloat) hf
    obtain rfl := Except.ok.inj h
    rw [aux_neg, iha hx (by simpa only [substituteExact] using hexact)]
    rfl
  | pow a n iha =>
    obtain ⟨x, hx, h⟩ := one (k := fun x => .ok (x.powIntFloat n)) hf
    obtain rfl := Except.ok.inj h
    rw [aux_pow, iha hx (by simpa only [substituteExact] using hexact)]
    rfl
  -- a real power, whose exponent may be an integer
  | rpow a p iha =>
    obtain ⟨x, hx, h⟩ := one (k := fun x => x.powRealFloat p) hf
    simp only [substituteExact, Bool.and_eq_true] at hexact
    rw [aux_rpow h (fun n hn => by simpa [Option.mem_def.mp hn] using hexact.2), iha hx hexact.1]
    rfl
  | fn f a iha =>
    obtain ⟨x, hx, h⟩ := one (k := fun x => .ok (.fn f x)) hf
    obtain rfl := Except.ok.inj h
    simp only [eval]
    rw [iha hx (by simpa only [substituteExact] using hexact)]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
