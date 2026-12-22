module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprDiff
public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval
public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprIsRegularAt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.ZPow

@[expose] public section

/-!
# The oracle's symbolic derivative is the derivative

Along the line `s ↦ (x + s dx, u + s du)`, at a point where the tree is smooth
(`DynExpr.IsRegularAt`), the tree's real value has the derivative `∑_v ∂_v e · δ_v`, where `∂_v e`
is the value of the symbolic derivative `DynExpr.diff n v e` and `δ = (dx, du)` the direction, the
inputs after the states. By induction on the tree: the sum, product, quotient and chain rules of
Mathlib against the rules of `diff`, its rewrites changing no value, and the stored
coefficients exact by the hypothesis. So `diff` is the partial derivative by each variable, and the
gradient applied to the direction is the derivative along every line.

## Inputs
* `e` – the tree
* `x` – the state at `s = 0`
* `dx` – the direction of the state
* `u` – the input at `s = 0`
* `du` – the direction of the input
* `t` – the point of the line the derivative is taken at

## Hypotheses
* `he` – the tree is smooth at the line's point at `t`

## Conclusion
* the value along the line has the derivative the symbolic derivatives give
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float DynExprDiff SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `step_add` is the sum. -/
private theorem aux_eval_add (x : Vec ℝ n) (u : Vec ℝ m) (a b : DynExpr 𝕋) :
    (step_add a b).eval x u = a.eval x u + b.eval x u := by
  unfold step_add
  split <;> simp [DynExpr.eval]

/-- `step_neg` is the negation. -/
private theorem aux_eval_neg (x : Vec ℝ n) (u : Vec ℝ m) (a : DynExpr 𝕋) :
    (step_neg a).eval x u = -a.eval x u := by
  unfold step_neg
  split <;> simp [DynExpr.eval]

/-- `step_sub` is the difference. -/
private theorem aux_eval_sub (x : Vec ℝ n) (u : Vec ℝ m) (a b : DynExpr 𝕋) :
    (step_sub a b).eval x u = a.eval x u - b.eval x u := by
  unfold step_sub
  split <;> simp [DynExpr.eval, aux_eval_neg, sub_eq_add_neg]

/-- `step_mul` is the product. -/
private theorem aux_eval_mul (x : Vec ℝ n) (u : Vec ℝ m) (a b : DynExpr 𝕋) :
    (step_mul a b).eval x u = a.eval x u * b.eval x u := by
  unfold step_mul
  split <;> simp [DynExpr.eval]

/-- `step_div` is the quotient. -/
private theorem aux_eval_div (x : Vec ℝ n) (u : Vec ℝ m) (a b : DynExpr 𝕋) :
    (step_div a b).eval x u = a.eval x u / b.eval x u := by
  unfold step_div
  split <;> simp [DynExpr.eval]

/-- A power is the integer power of its base. -/
private theorem aux_eval_pow (x : Vec ℝ n) (u : Vec ℝ m) (a : DynExpr 𝕋) (k : ℤ) :
    (a.pow k).eval x u = a.eval x u ^ k := by
  simp only [DynExpr.eval]
  split
  · conv_rhs => rw [← Int.toNat_of_nonneg ‹0 ≤ k›, zpow_natCast]
  · conv_rhs => rw [show k = -((-k).toNat : ℤ) by omega, zpow_neg, zpow_natCast]

/-- `step_pow` is the integer power. -/
private theorem aux_eval_stepPow (x : Vec ℝ n) (u : Vec ℝ m) (a : DynExpr 𝕋)
    (k : ℤ) : -- --- CONCL ---
    (step_pow a k).eval x u = a.eval x u ^ k := by -- --- PROOF ---
  -- the two shortcuts, then the power node
  unfold step_pow
  split
  · subst k; simp [DynExpr.eval]
  split
  · subst k; simp
  · exact aux_eval_pow x u a k

/-- The derivative of the variable `k` paired with the direction picks the direction's `k`. -/
private theorem aux_sum_single (δ : Fin (n + m) → ℝ) (k : Fin (n + m)) : -- --- CONCL ---
    ∑ v : Fin (n + m), (if (k : ℕ) = v then (1 : ℝ) else 0) * δ v = δ k := by -- --- PROOF ---
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [if_neg (fun h => hb (Fin.ext h).symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.hasDerivAt_eval_line {e : DynExpr 𝕋} {x dx : Vec ℝ n} {u du : Vec ℝ m} {t : ℝ}
    (he : e.IsRegularAt (x + t • dx) (u + t • du)) : -- --- CONCL ---
    HasDerivAt (fun s : ℝ => e.eval (x + s • dx) (u + s • du))
      (∑ v : Fin (n + m), (e.diff n v).eval (x + t • dx) (u + t • du) * Fin.append dx du v)
      t := by -- --- PROOF ---
  induction e with
  -- 1. a constant has derivative 0, a variable its direction
  | zero | one | const _ => simpa [DynExpr.eval, DynExpr.diff] using hasDerivAt_const t _
  | x i =>
    have hi : i < n := he
    have h := aux_sum_single (Fin.append dx du) (Fin.castAdd m ⟨i, hi⟩)
    simp only [Fin.append_left, Fin.val_castAdd] at h
    have hd : ∀ v : Fin (n + m), ((DynExpr.x i : DynExpr 𝕋).diff n v).eval (x + t • dx)
        (u + t • du) = if i = (v : ℕ) then 1 else 0 := fun v => by
      by_cases hv : i = (v : ℕ) <;> simp [DynExpr.diff, DynExpr.eval, hv]
    have hf : (fun s : ℝ => (DynExpr.x i : DynExpr 𝕋).eval (x + s • dx) (u + s • du))
        = fun s => x ⟨i, hi⟩ + s * dx ⟨i, hi⟩ := funext fun s => by simp [DynExpr.eval, hi]
    rw [Finset.sum_congr rfl fun v _ => by rw [hd v], hf]
    refine (((hasDerivAt_id t).mul_const (dx ⟨i, hi⟩)).const_add (x ⟨i, hi⟩)).congr_deriv ?_
    simpa using h.symm
  -- an input is the coordinate `n + j` of the stacked variables
  | u j =>
    have hj : j < m := he
    have h := aux_sum_single (Fin.append dx du) (Fin.natAdd n ⟨j, hj⟩)
    simp only [Fin.append_right, Fin.val_natAdd] at h
    have hd : ∀ v : Fin (n + m), ((DynExpr.u j : DynExpr 𝕋).diff n v).eval (x + t • dx)
        (u + t • du) = if n + j = (v : ℕ) then 1 else 0 := fun v => by
      by_cases hv : n + j = (v : ℕ) <;> simp [DynExpr.diff, DynExpr.eval, hv]
    have hf : (fun s : ℝ => (DynExpr.u j : DynExpr 𝕋).eval (x + s • dx) (u + s • du))
        = fun s => u ⟨j, hj⟩ + s * du ⟨j, hj⟩ := funext fun s => by simp [DynExpr.eval, hj]
    rw [Finset.sum_congr rfl fun v _ => by rw [hd v], hf]
    refine (((hasDerivAt_id t).mul_const (du ⟨j, hj⟩)).const_add (u ⟨j, hj⟩)).congr_deriv ?_
    simpa using h.symm
  -- 2. the sum, difference and product rules against `step_add`, `step_sub`, `step_mul`
  | add a b iha ihb =>
    refine ((iha he.1).add (ihb he.2)).congr_deriv ?_
    simp only [DynExpr.diff, aux_eval_add, add_mul, Finset.sum_add_distrib]
  | sub a b iha ihb =>
    refine ((iha he.1).sub (ihb he.2)).congr_deriv ?_
    simp only [DynExpr.diff, aux_eval_sub, sub_mul, Finset.sum_sub_distrib]
  | mul a b iha ihb =>
    refine ((iha he.1).mul (ihb he.2)).congr_deriv ?_
    simp only [DynExpr.diff, aux_eval_add, aux_eval_mul, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  -- 3. the chain rule through neg, sin, cos and exp
  | neg a iha =>
    refine (iha he).neg.congr_deriv ?_
    simp [DynExpr.diff, aux_eval_neg, Finset.sum_neg_distrib]
  | sin a iha =>
    refine (iha he).sin.congr_deriv ?_
    simp only [DynExpr.diff, aux_eval_mul, DynExpr.eval, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  | cos a iha =>
    refine (iha he).cos.congr_deriv ?_
    simp only [DynExpr.diff, aux_eval_neg, aux_eval_mul, DynExpr.eval, Finset.mul_sum,
      neg_mul, Finset.sum_neg_distrib]
    exact neg_inj.mpr (Finset.sum_congr rfl fun _ _ => by ring)
  | exp a iha =>
    refine (iha he).exp.congr_deriv ?_
    simp only [DynExpr.diff, aux_eval_mul, DynExpr.eval, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  -- 4. the inverse tangent, and the partial functions within their domains
  | atan a iha =>
    refine (iha he).arctan.congr_deriv ?_
    simp only [DynExpr.diff, aux_eval_div, DynExpr.eval, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp; ring
  | div a b iha ihb =>
    refine ((iha he.1).div (ihb he.2.1) he.2.2).congr_deriv ?_
    have hb := he.2.2
    simp only [DynExpr.diff, aux_eval_div, aux_eval_sub, aux_eval_mul, DynExpr.eval,
      div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    field_simp
  -- the root, the logarithm and the tangent
  | sqrt a iha =>
    refine ((iha he.1).sqrt he.2.1.ne').congr_deriv ?_
    simp only [DynExpr.diff, aux_eval_div, DynExpr.eval, he.2.2, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  | log a iha =>
    refine ((iha he.1).log he.2.ne').congr_deriv ?_
    simp only [DynExpr.diff, aux_eval_div, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  | tan a iha =>
    refine ((Real.hasDerivAt_tan he.2).comp t (iha he.1)).congr_deriv ?_
    simp only [DynExpr.diff, aux_eval_mul, DynExpr.eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [one_div, ← Real.inv_one_add_tan_sq he.2]
    simp
    ring
  -- 5. the power rule, its coefficient exact by the hypothesis
  | pow a k iha =>
    obtain ⟨ha, hk, hc⟩ := he
    simp only [aux_eval_pow]
    refine ((hasDerivAt_zpow k _ hk.symm).comp t (iha ha)).congr_deriv ?_
    by_cases h0 : k = 0
    · subst h0; simp [DynExpr.diff, DynExpr.eval]
    by_cases h1 : k = 1
    · subst h1; simp [DynExpr.diff]
    -- any other exponent: the coefficient reads back as `k`
    · have hcoef : toReal (if 0 ≤ k then nsmulUp k.toNat (FloatOps.one : 𝕋)
          else FloatOps.neg (nsmulUp (-k).toNat FloatOps.one)) = k := by
        split
        · rw [show k.toNat = k.natAbs by omega, hc, ← Int.cast_natCast]
          exact congrArg _ (by omega)
        · rw [toReal_neg, show (-k).toNat = k.natAbs by omega, hc, ← Int.cast_natCast,
            ← Int.cast_neg]
          exact congrArg _ (by omega)
      simp only [DynExpr.diff, if_neg h0, if_neg h1, aux_eval_mul, aux_eval_stepPow,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      simp only [DynExpr.eval, hcoef]
      ring

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
