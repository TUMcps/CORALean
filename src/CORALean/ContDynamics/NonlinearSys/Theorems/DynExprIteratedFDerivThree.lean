module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprUnitDir
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprDiffHasDerivAt
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularAtEventually
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularCheckSound

@[expose] public section

/-!
# The third derivative of a tree's value is the value of its third derivative tree

`Exact.` For a smooth tree whose first two derivative trees are smooth at the point, the iterated
Fréchet derivative of the value along three unit directions is the value of the tree derived by the
three variables. As the iterated derivative is symmetric, this is what makes the order of the
variables free.

## Inputs
* `e` – the tree
* `j` – the first variable
* `k` – the second variable
* `l` – the third variable
* `x` – the state
* `u` – the input of the point

## Hypotheses
* `h0` – the tree is smooth at the point
* `h1` – so is its derivative by the first variable
* `h2` – so is its derivative by the first two

## Conclusion
* the two values are equal
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic Filter Topology

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The derivative of a smooth tree's value along a variable is the value of its derivative. -/
private theorem DynExpr.aux_fderiv {e : DynExpr 𝕋} {z : Vec ℝ n × Vec ℝ m}
    (h : e.IsRegularAt z.1 z.2) (v : Fin (n + m)) : -- --- CONCL ---
    fderiv ℝ (fun y : Vec ℝ n × Vec ℝ m => e.eval y.1 y.2) z (DynExpr.unitDir v)
      = (e.diff n v).eval z.1 z.2 := by -- --- PROOF ---
  set w : Vec ℝ n × Vec ℝ m := DynExpr.unitDir v with hw
  have hF := ((h.contDiffAt (k := 1)).differentiableAt one_ne_zero).hasFDerivAt
  -- the derivative along the line through `z` in the direction `w`, computed both ways
  have hline : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have h1 := hF.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have h2 := DynExpr.hasDerivAt_eval_line (e := e) (x := z.1) (dx := w.1) (u := z.2) (du := w.2)
    (t := 0) (by simpa using h)
  have h3 := h1.unique h2
  simp only [zero_smul, add_zero] at h3
  -- only the variable `v` counts
  have hunit : ∀ i : Fin (n + m), Fin.append w.1 w.2 i = if i = v then 1 else 0 := fun i => by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; rfl
    | right i => rw [Fin.append_right]; rfl
  simpa [hunit] using h3

/-- One more derivative: if near `z` the derivative of order `r` along the last variables is the
value of a smooth tree, that of order `r + 1` is the value of the tree derived once more. -/
private theorem DynExpr.aux_succ {e t : DynExpr 𝕋} {z : Vec ℝ n × Vec ℝ m} {r : ℕ}
    {w : Fin r → Vec ℝ n × Vec ℝ m} (he : e.IsRegularAt z.1 z.2) (ht : t.IsRegularAt z.1 z.2)
    (h : ∀ᶠ y in 𝓝 z, iteratedFDeriv ℝ r (fun y : Vec ℝ n × Vec ℝ m => e.eval y.1 y.2) y w
      = t.eval y.1 y.2) (v : Fin (n + m)) : -- --- CONCL ---
    ∀ᶠ y in 𝓝 z, iteratedFDeriv ℝ (r + 1) (fun y : Vec ℝ n × Vec ℝ m => e.eval y.1 y.2) y
      (Fin.cons (DynExpr.unitDir v) w) = (t.diff n v).eval y.1 y.2 := by -- --- PROOF ---
  filter_upwards [h.eventually_nhds, DynExpr.IsRegularAt.eventually he,
    DynExpr.IsRegularAt.eventually ht] with y hy hey hty
  have hd := (hey.contDiffAt (k := ⊤)).differentiableAt_iteratedFDeriv (m := r)
    (WithTop.coe_lt_top _)
  rw [hd.iteratedFDeriv_succ_apply_left', Fin.cons_zero, Fin.tail_cons,
    Filter.EventuallyEq.fderiv_eq hy]
  exact DynExpr.aux_fderiv hty v


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.iteratedFDeriv_three {e : DynExpr 𝕋} {j k l : Fin (n + m)} {x : Vec ℝ n}
    {u : Vec ℝ m} (h0 : e.IsRegularAt x u) (h1 : (e.diff n j).IsRegularAt x u)
    (h2 : ((e.diff n j).diff n k).IsRegularAt x u) : -- --- CONCL ---
    iteratedFDeriv ℝ 3 (fun z : Vec ℝ n × Vec ℝ m => e.eval z.1 z.2) (x, u)
        ![DynExpr.unitDir l, DynExpr.unitDir k, DynExpr.unitDir j]
      = (((e.diff n j).diff n k).diff n l).eval x u := by -- --- PROOF ---
  -- the value itself, then the three derivatives
  have d0 : ∀ᶠ y in 𝓝 (x, u), iteratedFDeriv ℝ 0 (fun y : Vec ℝ n × Vec ℝ m => e.eval y.1 y.2) y
      ![] = e.eval y.1 y.2 := Eventually.of_forall fun y => iteratedFDeriv_zero_apply _
  exact (DynExpr.aux_succ (z := (x, u)) h0 h2 (DynExpr.aux_succ (z := (x, u)) h0 h1
    (DynExpr.aux_succ (z := (x, u)) h0 h0 d0 j) k) l).self_of_nhds

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
