module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprDiff
public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval
public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprIsSmooth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# The oracle's symbolic derivative is the derivative

For a tree of the proved fragment (`DynExpr.IsSmooth`), along the line `s ↦ (x + s dx, u + s du)`
the tree's real value has the derivative `∑_v ∂_v e · δ_v`, where `∂_v e` is the value of the
symbolic derivative `DynExpr.diff n v e` and `δ = (dx, du)` the direction, the inputs after the
states. By induction on the tree: the sum, product and chain rules of Mathlib against the rules of
`diff`, its zero and one shortcuts changing no value, and the power's coefficient exact by the
fragment. So `diff` is the partial derivative by each variable, and the gradient applied to the
direction is the derivative along every line.

## Inputs
* `e` – the tree
* `x` – the state at `s = 0`
* `dx` – the direction of the state
* `u` – the input at `s = 0`
* `du` – the direction of the input
* `t` – the point of the line the derivative is taken at

## Hypotheses
* `he` – the tree lies in the fragment

## Conclusion
* the value along the line has the derivative the symbolic derivatives give
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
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

/-- `step_sub` is the difference. -/
private theorem aux_eval_sub (x : Vec ℝ n) (u : Vec ℝ m) (a b : DynExpr 𝕋) :
    (step_sub a b).eval x u = a.eval x u - b.eval x u := by
  unfold step_sub
  split <;> simp [DynExpr.eval, sub_eq_add_neg]

/-- `step_mul` is the product. -/
private theorem aux_eval_mul (x : Vec ℝ n) (u : Vec ℝ m) (a b : DynExpr 𝕋) :
    (step_mul a b).eval x u = a.eval x u * b.eval x u := by
  unfold step_mul
  split <;> simp [DynExpr.eval]

/-- The derivative of the variable `k` paired with the direction picks the direction's `k`. -/
private theorem aux_sum_single (δ : Fin (n + m) → ℝ) (k : Fin (n + m)) : -- --- CONCL ---
    ∑ v : Fin (n + m), (if (k : ℕ) = v then (1 : ℝ) else 0) * δ v = δ k := by -- --- PROOF ---
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [if_neg (fun h => hb (Fin.ext h).symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.hasDerivAt_eval_line {e : DynExpr 𝕋} (he : e.IsSmooth n m) (x dx : Vec ℝ n)
    (u du : Vec ℝ m) (t : ℝ) : -- --- CONCL ---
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
    simp [DynExpr.diff, DynExpr.eval, Finset.sum_neg_distrib]
  | sin a iha =>
    refine (iha he).sin.congr_deriv ?_
    simp only [DynExpr.diff, aux_eval_mul, DynExpr.eval, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  | cos a iha =>
    refine (iha he).cos.congr_deriv ?_
    simp only [DynExpr.diff, aux_eval_mul, DynExpr.eval, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  | exp a iha =>
    refine (iha he.2).exp.congr_deriv ?_
    simp only [DynExpr.diff, aux_eval_mul, DynExpr.eval, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  -- 4. the power rule, its coefficient exact by the fragment
  | pow a k iha =>
    obtain ⟨hk, hc, ha⟩ := he
    have hf : (fun s : ℝ => (a.pow k).eval (x + s • dx) (u + s • du))
        = fun s => a.eval (x + s • dx) (u + s • du) ^ k.toNat :=
      funext fun s => by simp [DynExpr.eval, hk]
    rw [hf]
    refine ((iha ha).pow k.toNat).congr_deriv ?_
    by_cases h0 : k = 0
    · subst h0; simp [DynExpr.diff, DynExpr.eval]
    · have hk1 : 0 ≤ k - 1 := by omega
      have hN : (k - 1).toNat = k.toNat - 1 := by omega
      simp only [DynExpr.diff, if_neg h0, if_pos hk, aux_eval_mul, DynExpr.eval, if_pos hk1, hN,
        hc k.toNat le_rfl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  | div _ _ | sqrt _ | log _ | tan _ | atan _ => exact he.elim

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
