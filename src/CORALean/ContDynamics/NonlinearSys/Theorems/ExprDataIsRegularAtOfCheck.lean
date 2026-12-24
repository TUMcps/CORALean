module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval
public import CORALean.ContDynamics.NonlinearSys.Operations.ExprDataToDynExpr
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularCheckSound
public import CORALean.Global.ExprEval
public import CORALean.Global.ExprIsRegularAt

@[expose] public section

/-!
# The domain check of a box makes an expression regular on it

What `ExprData.diffFloat_hasDerivAt` asks of an expression at a point holds at every point of a box
that `DynExpr.isRegularCheck` accepts, so on such a box the symbolic derivative is the derivative.

## Inputs
* `e` – the expression
* `d` – its tree
* `p` – reduction depth of the elementary functions
* `X` – box of the states
* `U` – box of the inputs
* `x` – states
* `u` – inputs

## Hypotheses
* `hd` – `d` is the tree of `e`
* `h` – the check accepts the boxes
* `hx` – `x` lies in its box
* `hu` – `u` lies in its box

## Conclusion
* the expression is regular at `(x, u)`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The tree has the value of the expression, and is regular only where the expression is. -/
private theorem ExprData.aux_toDynExpr (x : Vec ℝ n) (u : Vec ℝ m)
    (e : ExprData 𝕋) : -- --- CONCL ---
    ∀ d ∈ e.toDynExpr n, d.IsRegularAt x u →
      let env := fun i => if h : i < n then x ⟨i, h⟩ else if h : i - n < m then u ⟨i - n, h⟩ else 0
      d.eval x u = e.eval env ∧ e.IsRegularAt env := by -- --- PROOF ---
  intro d hd
  induction e generalizing d with
  | const v => cases hd; exact fun _ => ⟨rfl, trivial⟩
  | var i =>
    cases hd
    intro _
    refine ⟨?_, trivial⟩
    simp only [eval]
    split_ifs <;> simp_all [DynExpr.eval]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    simp only [toDynExpr, Option.bind_eq_bind, Option.mem_def, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hd
    obtain ⟨a', ha, b', hb, rfl⟩ := hd
    intro h
    obtain ⟨h1, h2⟩ := iha a' ha h.1
    obtain ⟨h3, h4⟩ := ihb b' hb h.2
    exact ⟨by simp only [DynExpr.eval, eval, h1, h3], h2, h4⟩
  -- a quotient, whose divisor is not zero
  | div a b iha ihb =>
    simp only [toDynExpr, Option.bind_eq_bind, Option.mem_def, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hd
    obtain ⟨a', ha, b', hb, rfl⟩ := hd
    intro h
    obtain ⟨h1, h2⟩ := iha a' ha h.1
    obtain ⟨h3, h4⟩ := ihb b' hb h.2.1
    exact ⟨by simp only [DynExpr.eval, eval, h1, h3], h2, h4, h3 ▸ h.2.2⟩
  -- the operations of one operand
  | neg a ih =>
    simp only [toDynExpr, Option.bind_eq_bind, Option.mem_def, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hd
    obtain ⟨a', ha, rfl⟩ := hd
    intro h
    obtain ⟨h1, h2⟩ := ih a' ha h
    exact ⟨by simp only [DynExpr.eval, eval, h1], h2⟩
  | pow a k ih =>
    simp only [toDynExpr, Option.bind_eq_bind, Option.mem_def, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hd
    obtain ⟨a', ha, rfl⟩ := hd
    intro h
    obtain ⟨h1, h2⟩ := ih a' ha h.1
    refine ⟨?_, h2, (h1 ▸ h.2.1).symm⟩
    simp only [DynExpr.eval, eval, h1]
    split_ifs with hk
    · rw [← zpow_natCast, Int.toNat_of_nonneg hk]
    · rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
  -- the square root is the only real power of the trees
  | rpow a p ih =>
    simp only [toDynExpr] at hd
    split_ifs at hd with hp
    · simp only [Option.bind_eq_bind, Option.mem_def, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hd
      obtain ⟨a', ha, rfl⟩ := hd
      intro h
      obtain ⟨h1, h2⟩ := ih a' ha h.1
      have hp' : toReal p = 1 / 2 := by rw [← ToRat.toReal_toRat, hp]; norm_num
      exact ⟨by simp only [DynExpr.eval, eval, h1, hp', Real.sqrt_eq_rpow], h2, .inl
          (h1 ▸ h.2.1).ne'⟩
    · cases hd
  -- the functions, two of them with a condition
  | fn f a ih =>
    cases f <;> simp only [toDynExpr, Option.bind_eq_bind, Option.mem_def,
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, reduceCtorEq] at hd
    case log =>
      obtain ⟨a', ha, rfl⟩ := hd
      intro h
      obtain ⟨h1, h2⟩ := ih a' ha h.1
      exact ⟨by simp only [DynExpr.eval, eval, ExprFn.eval, h1], h2, (h1 ▸ h.2).ne'⟩
    case tan =>
      obtain ⟨a', ha, rfl⟩ := hd
      intro h
      obtain ⟨h1, h2⟩ := ih a' ha h.1
      exact ⟨by simp only [DynExpr.eval, eval, ExprFn.eval, h1], h2, h1 ▸ h.2⟩
    all_goals
      obtain ⟨a', ha, rfl⟩ := hd
      intro h
      obtain ⟨h1, h2⟩ := ih a' ha h
      exact ⟨by simp only [DynExpr.eval, eval, ExprFn.eval, h1], h2, trivial⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem ExprData.isRegularAt_of_isRegularCheck {e : ExprData 𝕋} {d : DynExpr 𝕋}
    (hd : d ∈ e.toDynExpr n) {p : ℕ} {X : Interval (Vec 𝕋 n)} {U : Interval (Vec 𝕋 m)}
    (h : d.isRegularCheck p X U = true) {x : Vec ℝ n} (hx : x ∈ X.toSet) {u : Vec ℝ m}
        (hu : u ∈ U.toSet) :
    e.IsRegularAt fun i => if h : i < n then x ⟨i, h⟩ else if h : i - n < m then u ⟨i - n, h⟩ else
        0 :=
  (aux_toDynExpr x u e d hd ((DynExpr.isRegularCheck_sound h).2 x hx u hu)).2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
