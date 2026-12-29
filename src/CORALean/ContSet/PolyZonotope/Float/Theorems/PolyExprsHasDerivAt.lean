module

public import CORALean.ContSet.PolyZonotope.Float.Operations.PolyExprs
public import CORALean.ContSet.PolyZonotope.Float.Operations.PolyWeightedExpr
public import CORALean.Global.ExprDiffFloatHasDerivAt
public import CORALean.Global.ExprFloatEval

@[expose] public section

/-!
# The handles of a polynomial zonotope are the derivatives of its polynomial

The expression of a coordinate evaluates to the polynomial of the stored floats, read exactly, and
every first and second derivative built from it has the value of the derivative. The rounding of
evaluating an expression in floats is not covered.

## Inputs
* `c` – center
* `G` – generators
* `E` – exponents
* `var` – variable of every factor
* `tol` – entries up to `tol` are left out

## Hypotheses
* none

## Conclusion
* the expression is the polynomial, and the built expressions are its derivatives
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n p h : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A polynomial tree: constants, variables, `+`, `-`, `*`, negation and powers from `2` on. -/
private def PolyZonotope.aux_IsPoly : ExprData 𝕋 → Prop
  | .const _ | .var _ => True
  | .add a b | .sub a b | .mul a b =>
    PolyZonotope.aux_IsPoly a ∧ PolyZonotope.aux_IsPoly b
  | .neg a => PolyZonotope.aux_IsPoly a
  | .pow a m => PolyZonotope.aux_IsPoly a ∧ 2 ≤ m
  | .div _ _ | .rpow _ _ | .fn _ _ => False

omit [ToRat 𝕋] in
/-- A polynomial tree is regular everywhere. -/
private theorem PolyZonotope.aux_regular (env : ℕ → ℝ) (f : ExprData 𝕋)
    (hf : PolyZonotope.aux_IsPoly f) : -- --- CONCL ---
    f.IsRegularAt env := by -- --- PROOF ---
  induction f with
  | const _ => trivial
  | var _ => trivial
  | add a b iha ihb => exact ⟨iha hf.1, ihb hf.2⟩
  | sub a b iha ihb => exact ⟨iha hf.1, ihb hf.2⟩
  | mul a b iha ihb => exact ⟨iha hf.1, ihb hf.2⟩
  | div a b _ _ => exact absurd hf id
  | neg a ih => exact ih hf
  | pow a m ih => exact ⟨ih hf.1, Or.inr (le_trans (by decide) hf.2)⟩
  | rpow a q _ => exact absurd hf id
  | fn g a _ => exact absurd hf id

/-- The constructors keep a polynomial tree polynomial. -/
private theorem PolyZonotope.aux_plus {a b : ExprData 𝕋} (ha : PolyZonotope.aux_IsPoly a)
    (hb : PolyZonotope.aux_IsPoly b) :
    PolyZonotope.aux_IsPoly (a.plusFloat b) := by
  unfold ExprData.plusFloat ExprData.foldFloat
  repeat' split
  all_goals first | assumption | trivial

private theorem PolyZonotope.aux_minus {a b : ExprData 𝕋} (ha : PolyZonotope.aux_IsPoly a)
    (hb : PolyZonotope.aux_IsPoly b) :
    PolyZonotope.aux_IsPoly (a.minusFloat b) := by
  unfold ExprData.minusFloat ExprData.foldFloat
  repeat' split
  all_goals first | assumption | trivial

private theorem PolyZonotope.aux_times {a b : ExprData 𝕋} (ha : PolyZonotope.aux_IsPoly a)
    (hb : PolyZonotope.aux_IsPoly b) :
    PolyZonotope.aux_IsPoly (a.timesFloat b) := by
  unfold ExprData.timesFloat ExprData.foldFloat
  repeat' split
  all_goals first | assumption | trivial

omit [SoundFloatArithmetic 𝕋] [ToRat 𝕋] in
private theorem PolyZonotope.aux_powInt {a : ExprData 𝕋} (ha : PolyZonotope.aux_IsPoly a) {m : ℤ}
    (hm : 0 ≤ m) : -- --- CONCL ---
    PolyZonotope.aux_IsPoly (a.powIntFloat m) := by -- --- PROOF ---
  unfold ExprData.powIntFloat
  split_ifs with h0 h1
  · trivial
  · exact ha
  · exact ⟨ha, by omega⟩

/-- The derivative of a polynomial tree is one. -/
private theorem PolyZonotope.aux_diff (v : ℕ) (f : ExprData 𝕋)
    (hf : PolyZonotope.aux_IsPoly f) : -- --- CONCL ---
    ∀ g, f.diffFloat v = .ok g → PolyZonotope.aux_IsPoly g := by -- --- PROOF ---
  -- a `do` block that returns came from an operand that returns
  have hbind : ∀ (x : Except String (ExprData 𝕋)) (k : ExprData 𝕋 → Except String (ExprData 𝕋))
      (g : ExprData 𝕋), (x >>= k) = .ok g → ∃ y, x = .ok y ∧ k y = .ok g := by
    intro x k g h
    cases x with
    | error e => cases h
    | ok y => exact ⟨y, rfl, h⟩
  -- case by case: the rules of the derivative call the constructors on polynomial trees
  induction f with
  | const _ => intro g hg; obtain rfl := Except.ok.inj hg; trivial
  | var _ => intro g hg; obtain rfl := Except.ok.inj hg; trivial
  | add a b iha ihb =>
    intro g hg
    obtain ⟨da, ha, hg⟩ := hbind _ _ _ hg
    obtain ⟨db, hb, hg⟩ := hbind _ _ _ hg
    obtain rfl := Except.ok.inj hg
    exact PolyZonotope.aux_plus (iha hf.1 _ ha) (ihb hf.2 _ hb)
  | sub a b iha ihb =>
    intro g hg
    obtain ⟨da, ha, hg⟩ := hbind _ _ _ hg
    obtain ⟨db, hb, hg⟩ := hbind _ _ _ hg
    obtain rfl := Except.ok.inj hg
    exact PolyZonotope.aux_minus (iha hf.1 _ ha) (ihb hf.2 _ hb)
  -- the product rule
  | mul a b iha ihb =>
    intro g hg
    obtain ⟨da, ha, hg⟩ := hbind _ _ _ hg
    obtain ⟨db, hb, hg⟩ := hbind _ _ _ hg
    obtain rfl := Except.ok.inj hg
    exact PolyZonotope.aux_plus (PolyZonotope.aux_times (iha hf.1 _ ha) hf.2)
      (PolyZonotope.aux_times hf.1 (ihb hf.2 _ hb))
  | div a b _ _ => exact absurd hf id
  | neg a ih =>
    intro g hg
    obtain ⟨da, ha, hg⟩ := hbind _ _ _ hg
    obtain rfl := Except.ok.inj hg
    have h := ih hf _ ha
    unfold ExprData.negFloat
    split <;> trivial
  -- the power rule lowers the exponent by one
  | pow a m ih =>
    intro g hg
    obtain ⟨da, ha, hg⟩ := hbind _ _ _ hg
    dsimp only at hg
    split_ifs at hg
    obtain rfl := Except.ok.inj hg
    have hm : (0 : ℤ) ≤ m - 1 := by
      have := hf.2
      omega
    exact PolyZonotope.aux_times (PolyZonotope.aux_times trivial
      (PolyZonotope.aux_powInt hf.1 hm)) (ih hf.1 _ ha)
  | rpow a q _ => exact absurd hf id
  | fn g a _ => exact absurd hf id

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] in
/-- A left fold keeps what every step keeps. -/
private theorem PolyZonotope.aux_fold {β : Type} {P : ExprData 𝕋 → Prop} (l : List β)
    (step : ExprData 𝕋 → β → ExprData 𝕋) (h : ∀ f b, P f → P (step f b)) :
    ∀ f, P f → P (l.foldl step f) := by
  induction l with
  | nil => exact fun _ hf => hf
  | cons b l ih => exact fun f hf => ih _ (h f b hf)

/-- The expression of a coordinate is a polynomial tree. -/
private theorem PolyZonotope.aux_coordinate (c : Vec 𝕋 n) (G : Fin h → Vec 𝕋 n)
    (E : Fin p → Fin h → ℕ) (var : Fin p → ℕ) (tol : 𝕋) (i : Fin n) : -- --- CONCL ---
    PolyZonotope.aux_IsPoly (PolyZonotope.coordinateExpr c G E var tol i) := by -- --- PROOF ---
  refine PolyZonotope.aux_fold _ _ (fun f j hf => ?_) _ trivial
  dsimp only
  split_ifs
  -- a kept generator adds its multiple of the monomial
  · refine PolyZonotope.aux_plus hf (PolyZonotope.aux_times trivial ?_)
    refine PolyZonotope.aux_fold _ _ (fun m k hm => ?_) _ trivial
    split_ifs
    · exact PolyZonotope.aux_times hm
        (PolyZonotope.aux_powInt (a := .var (var k)) trivial (Int.natCast_nonneg _))
    · exact hm
  · exact hf

/-- The monomial that is built, evaluated. -/
private theorem PolyZonotope.aux_monomial (E : Fin p → ℕ) (var : Fin p → ℕ) (env : ℕ → ℝ)
    (l : List (Fin p)) (m : ExprData 𝕋) : -- --- CONCL ---
    (l.foldl (fun m k => if 0 < E k then
        m.timesFloat ((ExprData.var (var k)).powIntFloat (E k)) else m) m).eval env
      = m.eval env * (l.map fun k => env (var k) ^ E k).prod := by -- --- PROOF ---
  induction l generalizing m with
  | nil => simp
  | cons k l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, ← mul_assoc]
    congr 1
    split_ifs with hk
    · rw [ExprData.eval_timesFloat, ExprData.eval_powIntFloat, zpow_natCast]
      rfl
    · rw [Nat.eq_zero_of_not_pos hk, pow_zero, mul_one]

/-- The expression of a coordinate evaluates to the polynomial. -/
private theorem PolyZonotope.aux_eval_coordinateExpr (c : Vec 𝕋 n) (G : Fin h → Vec 𝕋 n)
    (E : Fin p → Fin h → ℕ) (var : Fin p → ℕ) (tol : 𝕋) (i : Fin n) (env : ℕ → ℝ) : -- --- CONCL ---
    (PolyZonotope.coordinateExpr c G E var tol i).eval env
      = toReal (c i) + ∑ j, if ltStrict tol (absolute (G j i))
          then toReal (G j i) * ∏ k, env (var k) ^ E k j else 0 := by -- --- PROOF ---
  -- the generators one after the other
  have fold : ∀ (l : List (Fin h)) (f : ExprData 𝕋),
      (l.foldl (fun f j =>
        let m := (List.finRange p).foldl (fun m k => if 0 < E k j then
          m.timesFloat ((ExprData.var (var k)).powIntFloat (E k j)) else m) (.const one)
        if ltStrict tol (absolute (G j i)) then
          f.plusFloat ((ExprData.const (G j i)).timesFloat m) else f) f).eval env
        = f.eval env + (l.map fun j => if ltStrict tol (absolute (G j i))
            then toReal (G j i) * ∏ k, env (var k) ^ E k j else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      intro f
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
      congr 1
      dsimp only
      split_ifs
      -- a kept generator
      · rw [ExprData.eval_plusFloat, ExprData.eval_timesFloat, PolyZonotope.aux_monomial]
        simp [ExprData.eval, toReal_one, Fin.prod_univ_def]
      · rw [add_zero]
  rw [PolyZonotope.coordinateExpr, fold, Fin.sum_univ_def]
  rfl

/-- The first derivative that is built has the value of the derivative of the polynomial. -/
private theorem PolyZonotope.aux_coordinateExpr_hasDerivAt (c : Vec 𝕋 n) (G : Fin h → Vec 𝕋 n)
    (E : Fin p → Fin h → ℕ) (var : Fin p → ℕ) (tol : 𝕋) (i : Fin n) (env : ℕ → ℝ) (v : ℕ)
    {g : ExprData 𝕋}
    (hg : (PolyZonotope.coordinateExpr c G E var tol i).diffFloat v = .ok g) : -- --- CONCL ---
    HasDerivAt (fun t => (PolyZonotope.coordinateExpr c G E var tol i).eval
      (Function.update env v t)) (g.eval env) (env v) := by -- --- PROOF ---
  exact ExprData.diffFloat_hasDerivAt v _ hg
    (PolyZonotope.aux_regular env _ (PolyZonotope.aux_coordinate c G E var tol i))

/-- The second derivative that is built has the value of the derivative of the first. -/
private theorem PolyZonotope.aux_coordinateExpr_hasDerivAt_two (c : Vec 𝕋 n) (G : Fin h → Vec 𝕋 n)
    (E : Fin p → Fin h → ℕ) (var : Fin p → ℕ) (tol : 𝕋) (i : Fin n) (env : ℕ → ℝ) (v w : ℕ)
    {g g₂ : ExprData 𝕋} (hg : (PolyZonotope.coordinateExpr c G E var tol i).diffFloat v = .ok g)
    (hg₂ : g.diffFloat w = .ok g₂) : -- --- CONCL ---
    HasDerivAt (fun t => g.eval (Function.update env w t)) (g₂.eval env)
      (env w) := by -- --- PROOF ---
  exact ExprData.diffFloat_hasDerivAt w g hg₂ (PolyZonotope.aux_regular env g
    (PolyZonotope.aux_diff v _ (PolyZonotope.aux_coordinate c G E var tol i) g hg))

/-- The same for the weighted sum of the coordinates, the added terms' Hessian. -/
private theorem PolyZonotope.aux_weightedExpr_hasDerivAt_two (c : Vec 𝕋 n) (G : Fin h → Vec 𝕋 n)
    (E : Fin p → Fin h → ℕ) (var : Fin p → ℕ) (tol : 𝕋) (first : ℕ) (env : ℕ → ℝ) (v w : ℕ)
    {g g₂ : ExprData 𝕋}
    (hg : (PolyZonotope.weightedExpr first
      (PolyZonotope.coordinateExpr c G E var tol)).diffFloat v = .ok g)
    (hg₂ : g.diffFloat w = .ok g₂) : -- --- CONCL ---
    HasDerivAt (fun t => g.eval (Function.update env w t)) (g₂.eval env)
      (env w) := by -- --- PROOF ---
  have hpoly : PolyZonotope.aux_IsPoly (PolyZonotope.weightedExpr first
      (PolyZonotope.coordinateExpr c G E var tol)) :=
    PolyZonotope.aux_fold _ _ (fun f i hf => PolyZonotope.aux_plus hf
      (PolyZonotope.aux_times (a := .var (first + i.val)) trivial
        (PolyZonotope.aux_coordinate c G E var tol i))) _ trivial
  exact ExprData.diffFloat_hasDerivAt w g hg₂
    (PolyZonotope.aux_regular env g (PolyZonotope.aux_diff v _ hpoly g hg))


-- =======================================  MAIN THEOREM  ======================================= --

/-- The expression of a coordinate is the polynomial, and the expressions that the handles build
from it, also of the weighted sum of the coordinates, are its derivatives. -/
theorem PolyZonotope.coordinateExpr_hasDerivAt (c : Vec 𝕋 n) (G : Fin h → Vec 𝕋 n)
    (E : Fin p → Fin h → ℕ) (var : Fin p → ℕ) (tol : 𝕋) : -- --- CONCL ---
    let f := PolyZonotope.coordinateExpr c G E var tol
    -- the value
    (∀ i env, (f i).eval env = toReal (c i) + ∑ j, if ltStrict tol (absolute (G j i))
        then toReal (G j i) * ∏ k, env (var k) ^ E k j else 0)
      -- the Jacobian
      ∧ (∀ i env v g, (f i).diffFloat v = .ok g →
        HasDerivAt (fun t => (f i).eval (Function.update env v t)) (g.eval env) (env v))
      -- the Hessian of a coordinate
      ∧ (∀ i env v w g g₂, (f i).diffFloat v = .ok g → g.diffFloat w = .ok g₂ →
        HasDerivAt (fun t => g.eval (Function.update env w t)) (g₂.eval env) (env w))
      -- the Hessian of the weighted coordinates
      ∧ ∀ first env v w g g₂, (PolyZonotope.weightedExpr first f).diffFloat v = .ok g →
        g.diffFloat w = .ok g₂ → HasDerivAt (fun t => g.eval (Function.update env w t))
          (g₂.eval env) (env w) := by -- --- PROOF ---
  intro f
  refine ⟨fun i env => ?_, fun i env v g hg => ?_, fun i env v w g g₂ hg hg₂ => ?_,
    fun first env v w g g₂ hg hg₂ => ?_⟩
  · exact PolyZonotope.aux_eval_coordinateExpr c G E var tol i env
  · exact PolyZonotope.aux_coordinateExpr_hasDerivAt c G E var tol i env v hg
  · exact PolyZonotope.aux_coordinateExpr_hasDerivAt_two c G E var tol i env v w hg hg₂
  · exact PolyZonotope.aux_weightedExpr_hasDerivAt_two c G E var tol first env v w hg hg₂


end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
