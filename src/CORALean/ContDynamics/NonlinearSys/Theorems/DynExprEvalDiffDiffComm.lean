module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprDiffHasDerivAt
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularAtContDiffAt
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

/-!
# The second derivative trees of a dynamics tree commute

At a point where a tree and its derivatives by the variables `a` and `b` are smooth, the two second
derivative trees, by `a` then `b` and by `b` then `a`, have the same real value: Schwarz's theorem
for the tree's value, whose Fréchet derivative near the point is the gradient the first derivative
trees give (`hasDerivAt_eval_line`), the smooth points being open. So the model of the dynamics may
build one of the two trees for both entries of the Hessian.

## Inputs
* `e` – tree
* `a` – first variable, the inputs numbered after the states
* `b` – second variable
* `x` – state value
* `u` – input value

## Hypotheses
* `he` – the tree is smooth at `(x, u)`
* `hd` – its derivative by every variable is smooth at `(x, u)`

## Conclusion
* both second derivative trees have the same value at `(x, u)`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Filter Topology

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The points at which a tree is smooth are open. -/
private theorem aux_eventually_isRegularAt {e : DynExpr 𝕋} {z : Vec ℝ n × Vec ℝ m}
    (h : e.IsRegularAt z.1 z.2) : -- --- CONCL ---
    ∀ᶠ y in 𝓝 z, e.IsRegularAt y.1 y.2 := by -- --- PROOF ---
  -- the value of a smooth subtree is continuous at the point
  have hc : ∀ {a : DynExpr 𝕋}, a.IsRegularAt z.1 z.2 →
      ContinuousAt (fun y : Vec ℝ n × Vec ℝ m => a.eval y.1 y.2) z :=
    fun h => h.contDiffAt.continuousAt
  induction e with
  -- leaves hold everywhere, total operations where their operands do
  | zero | one | const _ => exact Eventually.of_forall fun _ => trivial
  | x i => exact Eventually.of_forall fun _ => h
  | u j => exact Eventually.of_forall fun _ => h
  | add a b iha ihb => exact (iha h.1).and (ihb h.2)
  | sub a b iha ihb => exact (iha h.1).and (ihb h.2)
  | mul a b iha ihb => exact (iha h.1).and (ihb h.2)
  | neg a iha => exact iha h
  | sin a iha => exact iha h
  | cos a iha => exact iha h
  | exp a iha => exact iha h
  | atan a iha => exact iha h
  -- the partial operations: a strict condition on a continuous value stays nearby
  | div a b iha ihb =>
    exact (iha h.1).and ((ihb h.2.1).and ((hc h.2.1).eventually_ne h.2.2))
  | sqrt a iha =>
    exact (iha h.1).and ((continuousAt_const.eventually_lt (hc h.1) h.2.1).and
      (Eventually.of_forall fun _ => h.2.2))
  | log a iha => exact (iha h.1).and (continuousAt_const.eventually_lt (hc h.1) h.2)
  | tan a iha =>
    exact (iha h.1).and ((Real.continuous_cos.continuousAt.comp (hc h.1)).eventually_ne h.2)
  | pow a k iha =>
    refine (iha h.1).and (Eventually.and ?_ (Eventually.of_forall fun _ => h.2.2))
    by_cases hk : 0 ≤ k
    · exact Eventually.of_forall fun _ => Or.inl hk
    · exact ((hc h.1).eventually_ne (h.2.1.resolve_left hk)).mono fun _ hy => Or.inr hy

/-- The coordinate `v` of the stacked variables `(x, u)` as a continuous linear map. -/
private noncomputable def aux_proj (v : Fin (n + m)) : (Vec ℝ n × Vec ℝ m) →L[ℝ] ℝ :=
  Fin.addCases (motive := fun _ => (Vec ℝ n × Vec ℝ m) →L[ℝ] ℝ)
    (fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (Vec ℝ n) (Vec ℝ m)))
    (fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (Vec ℝ n) (Vec ℝ m))) v

/-- The coordinate map reads the stacked vector. -/
private theorem aux_proj_apply (v : Fin (n + m)) (w : Vec ℝ n × Vec ℝ m) :
    aux_proj v w = Fin.append w.1 w.2 v := by
  induction v using Fin.addCases with
  | left j => simp [aux_proj]
  | right j => simp [aux_proj]

/-- The Fréchet derivative of a smooth tree's value is the gradient of its derivative trees. -/
private theorem aux_hasFDerivAt {e : DynExpr 𝕋} {z : Vec ℝ n × Vec ℝ m}
    (h : e.IsRegularAt z.1 z.2) : -- --- CONCL ---
    HasFDerivAt (fun y : Vec ℝ n × Vec ℝ m => e.eval y.1 y.2)
      (∑ v : Fin (n + m), (e.diff n v).eval z.1 z.2 • aux_proj v) z := by -- --- PROOF ---
  have hF := (h.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
  refine hF.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  -- the derivative along the line through `z` in the direction `w`, computed both ways
  have hline : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have h1 := hF.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have h2 := DynExpr.hasDerivAt_eval_line (e := e) (x := z.1) (dx := w.1) (u := z.2) (du := w.2)
    (t := 0) (by simpa using h)
  have h3 := h1.unique h2
  simp only [zero_smul, add_zero] at h3
  rw [sum_apply]
  refine h3.trans (Finset.sum_congr rfl fun v _ => ?_)
  rw [smul_apply, smul_eq_mul, aux_proj_apply]


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.eval_diff_diff_comm {e : DynExpr 𝕋} {a b : Fin (n + m)} {x : Vec ℝ n}
    {u : Vec ℝ m} (he : e.IsRegularAt x u)
    (hd : ∀ v : Fin (n + m), (e.diff n v).IsRegularAt x u) : -- --- CONCL ---
    ((e.diff n a).diff n b).eval x u = ((e.diff n b).diff n a).eval x u := by -- --- PROOF ---
  -- the unit direction of the variable `k`
  have hunit : ∀ k : Fin (n + m), ∃ w : Vec ℝ n × Vec ℝ m,
      ∀ v : Fin (n + m), aux_proj v w = if v = k then (1 : ℝ) else 0 := fun k => by
    refine ⟨(fun j => if Fin.castAdd m j = k then 1 else 0,
      fun j => if Fin.natAdd n j = k then 1 else 0), fun v => ?_⟩
    induction v using Fin.addCases with
    | left j => exact (aux_proj_apply _ _).trans (Fin.append_left _ _ j)
    | right j => exact (aux_proj_apply _ _).trans (Fin.append_right _ _ j)
  -- 1. near the point the derivative is the gradient, itself differentiable at the point
  have hf : ∀ᶠ y in 𝓝 ((x, u) : Vec ℝ n × Vec ℝ m), HasFDerivAt
      (fun y : Vec ℝ n × Vec ℝ m => e.eval y.1 y.2)
      (∑ v : Fin (n + m), (e.diff n v).eval y.1 y.2 • aux_proj v) y :=
    (aux_eventually_isRegularAt (z := (x, u)) he).mono fun y hy => aux_hasFDerivAt hy
  have hx := HasFDerivAt.fun_sum (u := Finset.univ) fun (v : Fin (n + m)) _ =>
    (aux_hasFDerivAt (z := (x, u)) (hd v)).smul_const (aux_proj (n := n) (m := m) v)
  -- 2. Schwarz's theorem, read at the two unit directions
  obtain ⟨wa, ha⟩ := hunit a
  obtain ⟨wb, hb⟩ := hunit b
  have h := second_derivative_symmetric_of_eventually hf hx wa wb
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ha, hb, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  exact h.symm

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
