module

public import CORALean.Global.ElementaryDerivBounds
public import CORALean.Global.ExprFloatEval
public import CORALean.Global.ExprIsRegularAt
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

/-!
# CORA.cpp's symbolic derivative is the derivative

Where the expression has a derivative (`ExprData.IsRegularAt`), the tree that
`ExprData.diffFloat i` builds has the value of the partial derivative by the variable `i`: the sum,
product, quotient and chain rules through constructors that keep every value, with no constant
rounded.

## Inputs
* `i` – variable
* `f` – expression
* `g` – the tree of its derivative
* `env` – value of every variable

## Hypotheses
* `hg` – `diffFloat i` returns `g`
* `hf` – `f` is differentiable node by node at `env`

## Conclusion
* `f` as a function of the variable `i` alone has the derivative `g` at `env`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The derivative of the area hyperbolic tangent. -/
private theorem aux_artanh {x : ℝ} (h₁ : -1 < x) (h₂ : x < 1) : -- --- CONCL ---
    HasDerivAt Real.artanh (-(1 / (x ^ 2 - 1))) x := by -- --- PROOF ---
  have hp : 0 < 1 + x := by linarith
  have hm : 0 < 1 - x := by linarith
  -- half the logarithm of the quotient near `x`
  have hd : HasDerivAt (fun y : ℝ => (Real.log (1 + y) - Real.log (1 - y)) / 2)
      ((1 / (1 + x) - -1 / (1 - x)) / 2) x :=
    ((((hasDerivAt_id x).const_add 1).log hp.ne').sub
      (((hasDerivAt_id x).const_sub 1).log hm.ne')).div_const 2
  have he : (1 / (1 + x) - -1 / (1 - x)) / 2 = -(1 / (x ^ 2 - 1)) := by
    have : x ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  rw [he] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h₁ h₂] with y hy
  have h1 : 0 < 1 + y := by linarith [hy.1]
  have h2 : 0 < 1 - y := by linarith [hy.2]
  rw [Real.artanh, Real.log_sqrt (div_pos h1 h2).le, Real.log_div h1.ne' h2.ne']

/-- The derivative of a real power by its base: `a^(p-1)`. -/
private theorem aux_powDiff (a : ExprData 𝕋) (p : 𝕋) {env : ℕ → ℝ}
    (h : a.eval env ≠ 0 ∨ 1 < toReal p) : -- --- CONCL ---
    (a.powDiffFloat p).eval env = a.eval env ^ (toReal p - 1) := by -- --- PROOF ---
  unfold ExprData.powDiffFloat
  dsimp only
  split_ifs with hq
  · rw [ExprData.eval_powRealFloat, ← ToRat.toReal_toRat, hq]
    push_cast
    rw [ToRat.toReal_toRat]
  · simp only [ExprData.eval]
    rcases eq_or_ne (a.eval env) 0 with h0 | h0
    · have hp := h.resolve_left (not_not.mpr h0)
      rw [h0, div_zero, Real.zero_rpow (by linarith)]
    · exact (Real.rpow_sub_one h0 _).symm

/-- The square root as CORA.cpp's real power. -/
private theorem aux_root (e : ExprData 𝕋) (env : ℕ → ℝ) :
    (e.powRealFloat (FloatOps.half FloatOps.one)).eval env = √(e.eval env) := by
  rw [ExprData.eval_powRealFloat, toReal_half, toReal_one, Real.sqrt_eq_rpow]

/-- What `diffFloat` builds of a function's derivative at the operand `a`, given `a`'s. -/
private theorem aux_fn (i : ℕ) (f : ExprFn) (a : ExprData 𝕋) {da g : ExprData 𝕋}
    (hda : a.diffFloat i = .ok da) (hg : (ExprData.fn f a).diffFloat i = .ok g) {env : ℕ → ℝ}
    (hf : f.IsRegularAt (a.eval env)) : -- --- CONCL ---
    ∃ d, HasDerivAt f.eval d (a.eval env) ∧ g.eval env = d * da.eval env := by -- --- PROOF ---
  have ho : (ExprData.const (FloatOps.one : 𝕋)).eval env = 1 := toReal_one
  -- a quotient `1 / e` as a factor
  have quot : ∀ {e : ExprData 𝕋}, ((ExprData.const FloatOps.one).rdivideFloat e).bind
      (fun q => .ok (q.timesFloat da)) = .ok g → g.eval env = 1 / e.eval env * da.eval env := by
    intro e h
    cases hq : (ExprData.const (FloatOps.one : 𝕋)).rdivideFloat e with
    | error s => rw [hq] at h; cases h
    | ok q =>
      rw [hq] at h
      obtain rfl := Except.ok.inj h
      rw [ExprData.eval_timesFloat, ExprData.eval_rdivideFloat hq, ho]
  -- a negated quotient `-(1 / e)` as a factor
  have nquot : ∀ {e : ExprData 𝕋}, ((ExprData.const FloatOps.one).rdivideFloat e).bind
      (fun q => .ok (q.negFloat.timesFloat da)) = .ok g →
        g.eval env = -(1 / e.eval env) * da.eval env := by
    intro e h
    cases hq : (ExprData.const (FloatOps.one : 𝕋)).rdivideFloat e with
    | error s => rw [hq] at h; cases h
    | ok q =>
      rw [hq] at h
      obtain rfl := Except.ok.inj h
      rw [ExprData.eval_timesFloat, ExprData.eval_negFloat, ExprData.eval_rdivideFloat hq, ho]
  simp only [ExprData.diffFloat, hda] at hg
  -- the integer square of the operand
  have hsq : (a.powIntFloat 2).eval env = a.eval env ^ 2 := by
    rw [ExprData.eval_powIntFloat]
    norm_cast
  -- the functions whose derivative is a function of the operand
  cases f <;> simp only [ExprFn.eval, ExprFn.IsRegularAt] at hf ⊢
  case sin =>
    obtain rfl := Except.ok.inj hg
    exact ⟨_, Real.hasDerivAt_sin _, ExprData.eval_timesFloat _ _ _⟩
  case cos =>
    obtain rfl := Except.ok.inj hg
    refine ⟨_, Real.hasDerivAt_cos _, ?_⟩
    rw [ExprData.eval_negFloat, ExprData.eval_timesFloat, neg_mul]
    rfl
  case exp =>
    obtain rfl := Except.ok.inj hg
    exact ⟨_, Real.hasDerivAt_exp _, ExprData.eval_timesFloat _ _ _⟩
  case sinh =>
    obtain rfl := Except.ok.inj hg
    exact ⟨_, Real.hasDerivAt_sinh _, ExprData.eval_timesFloat _ _ _⟩
  case cosh =>
    obtain rfl := Except.ok.inj hg
    exact ⟨_, Real.hasDerivAt_cosh _, ExprData.eval_timesFloat _ _ _⟩
  -- the tangents, by their own squares
  case tan =>
    obtain rfl := Except.ok.inj hg
    refine ⟨_, Real.hasDerivAt_tan hf, ?_⟩
    rw [ExprData.eval_timesFloat, ExprData.eval_plusFloat, ExprData.eval_powIntFloat, ho]
    congr 1
    show 1 + Real.tan (a.eval env) ^ (2 : ℤ) = _
    have h := Real.sin_sq_add_cos_sq (a.eval env)
    rw [Real.tan_eq_sin_div_cos]
    norm_cast
    field_simp
    linarith
  case tanh =>
    obtain rfl := Except.ok.inj hg
    refine ⟨_, hasDerivAt_tanh _, ?_⟩
    rw [ExprData.eval_timesFloat, ExprData.eval_minusFloat, ExprData.eval_powIntFloat, ho]
    norm_cast
  -- the logarithm
  case log =>
    refine ⟨_, Real.hasDerivAt_log hf, ?_⟩
    rw [quot hg, one_div]
  -- the inverse trigonometric functions
  case asin =>
    refine ⟨_, Real.hasDerivAt_arcsin hf.1 hf.2, ?_⟩
    rw [quot hg, aux_root, ExprData.eval_minusFloat, hsq, ho]
  case acos =>
    refine ⟨_, Real.hasDerivAt_arccos hf.1 hf.2, ?_⟩
    rw [nquot hg, aux_root, ExprData.eval_minusFloat, hsq, ho]
  case atan =>
    refine ⟨_, Real.hasDerivAt_arctan _, ?_⟩
    rw [quot hg, ExprData.eval_plusFloat, hsq, ho, add_comm]
  -- the inverse hyperbolic functions
  case asinh =>
    refine ⟨_, Real.hasDerivAt_arsinh _, ?_⟩
    rw [quot hg, aux_root, ExprData.eval_plusFloat, hsq, ho, add_comm, one_div]
  case acosh =>
    refine ⟨_, Real.hasDerivAt_arcosh hf, ?_⟩
    rw [quot hg, ExprData.eval_timesFloat, aux_root, aux_root, ExprData.eval_minusFloat,
      ExprData.eval_plusFloat, ho, ← Real.sqrt_mul (by linarith), one_div]
    congr 3
    ring_nf
  case atanh =>
    refine ⟨_, aux_artanh hf.1 hf.2, ?_⟩
    rw [nquot hg, ExprData.eval_minusFloat, hsq, ho]

omit [ToRat 𝕋] in
/-- The operand's value along the variable `i`, at the point itself. -/
private theorem aux_update (i : ℕ) (a : ExprData 𝕋) (env : ℕ → ℝ) :
    a.eval (Function.update env i (env i)) = a.eval env := by
  rw [Function.update_eq_self]


-- =======================================  MAIN THEOREM  ======================================= --

theorem ExprData.diffFloat_hasDerivAt (i : ℕ) (f : ExprData 𝕋) {g : ExprData 𝕋} {env : ℕ → ℝ}
    (hg : f.diffFloat i = .ok g) (hf : f.IsRegularAt env) : -- --- CONCL ---
    HasDerivAt (fun t => f.eval (Function.update env i t)) (g.eval env)
      (env i) := by -- --- PROOF ---
  have hz : (ExprData.const (FloatOps.zero : 𝕋)).eval env = 0 := toReal_zero
  -- the derivative of an operand, if a step goes on with it
  have one : ∀ {a : ExprData 𝕋} {k : ExprData 𝕋 → Except String (ExprData 𝕋)} {g : ExprData 𝕋},
      ((a.diffFloat i).bind k) = .ok g → ∃ x, a.diffFloat i = .ok x ∧ k x = .ok g := by
    intro a k g h
    cases ha : a.diffFloat i with
    | error e => rw [ha] at h; cases h
    | ok x => exact ⟨x, rfl, by rw [ha] at h; exact h⟩
  -- the leaves
  induction f generalizing g with
  | const v =>
    obtain rfl := Except.ok.inj hg
    rw [hz]
    exact hasDerivAt_const _ _
  | var j =>
    obtain rfl := Except.ok.inj hg
    simp only [eval]
    split_ifs with h
    · subst h
      simp only [Function.update_self, toReal_one]
      exact hasDerivAt_id _
    · simp only [Function.update_of_ne h, toReal_zero]
      exact hasDerivAt_const _ _
  -- the nodes of two operands
  | add a b iha ihb =>
    obtain ⟨x, hx, h⟩ := one hg
    obtain ⟨y, hy, h⟩ := one h
    obtain rfl := Except.ok.inj h
    rw [eval_plusFloat]
    exact (iha hx hf.1).add (ihb hy hf.2)
  | sub a b iha ihb =>
    obtain ⟨x, hx, h⟩ := one hg
    obtain ⟨y, hy, h⟩ := one h
    obtain rfl := Except.ok.inj h
    rw [eval_minusFloat]
    exact (iha hx hf.1).sub (ihb hy hf.2)
  -- the product and the quotient rule
  | mul a b iha ihb =>
    obtain ⟨x, hx, h⟩ := one hg
    obtain ⟨y, hy, h⟩ := one h
    obtain rfl := Except.ok.inj h
    rw [eval_plusFloat, eval_timesFloat, eval_timesFloat]
    have hd := (iha hx hf.1).mul (ihb hy hf.2)
    simp only [aux_update] at hd
    exact hd
  | div a b iha ihb =>
    obtain ⟨x, hx, h⟩ := one hg
    obtain ⟨y, hy, h⟩ := one h
    rw [eval_rdivideFloat h, eval_minusFloat, eval_timesFloat, eval_timesFloat, eval_timesFloat,
      ← sq]
    have hd := (iha hx hf.1).div (ihb hy hf.2.1) (by rw [aux_update]; exact hf.2.2)
    simp only [aux_update] at hd
    exact hd
  -- the nodes of one operand
  | neg a iha =>
    obtain ⟨x, hx, h⟩ := one hg
    obtain rfl := Except.ok.inj h
    rw [eval_negFloat]
    exact (iha hx hf).neg
  -- the powers
  | pow a n iha =>
    obtain ⟨x, hx, h⟩ := one hg
    dsimp only at h
    split_ifs at h with hn
    obtain rfl := Except.ok.inj h
    have hc : toReal (exprIntFloat n : 𝕋) = n := by
      rw [← ToRat.toReal_toRat, hn, Rat.cast_intCast]
    rw [eval_timesFloat, eval_timesFloat, eval_powIntFloat, ← aux_update i a env]
    simp only [eval, hc]
    exact (hasDerivAt_zpow n _ (by rw [aux_update]; exact hf.2)).comp _ (iha hx hf.1)
  | rpow a p iha =>
    obtain ⟨x, hx, h⟩ := one hg
    obtain rfl := Except.ok.inj h
    rw [eval_timesFloat, eval_timesFloat, aux_powDiff a p hf.2, ← aux_update i a env]
    exact (Real.hasDerivAt_rpow_const (by rw [aux_update]; exact hf.2.imp_right le_of_lt)).comp _
      (iha hx hf.1)
  -- a function, by the chain rule
  | fn f a iha =>
    obtain ⟨x, hx, -⟩ := one hg
    obtain ⟨d, hd, he⟩ := aux_fn i f a hx hg hf.2
    rw [he]
    rw [← aux_update i a env] at hd
    exact HasDerivAt.comp (env i) hd (iha hx hf.1)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
