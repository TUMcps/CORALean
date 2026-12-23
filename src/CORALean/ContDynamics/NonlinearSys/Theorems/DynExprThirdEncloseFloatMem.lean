module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprThirdEncloseFloat
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprUnitDir
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprDiffHasDerivAt
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularAtEventually
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularCheckSound
public import Mathlib.Analysis.Analytic.IteratedFDeriv

@[expose] public section

/-!
# The range of `DynExpr.thirdEncloseFloat` holds the third derivative

Where a tree is smooth its value is analytic, and the derivative along a variable is the value of
the symbolic derivative (`DynExpr.hasDerivAt_eval_line`), at the point and near it. So the third
derivative of the value along the variables `j`, `k`, `l` is the value of the tree derived three
times, which its range holds. It is symmetric: one range serves the six orders of the variables.

## Inputs
* `p` – the tuning of the elementary functions
* `X` – box of the state
* `U` – box of the input
* `e` – the tree
* `j` – first variable
* `k` – second variable
* `l` – third variable

## Hypotheses
* none

## Conclusion
* if a range is returned, at every point of the box the third derivative of the tree's value along
  the three variables, in any order, lies in it
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic Filter Topology

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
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

omit [ToRat 𝕋] in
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

theorem DynExpr.thirdEncloseFloat_mem {p : ℕ} {X : Interval (Vec 𝕋 n)} {U : Interval (Vec 𝕋 m)}
    {e : DynExpr 𝕋} {j k l : Fin (n + m)} : -- --- CONCL ---
    ∀ I ∈ e.thirdEncloseFloat p X U j k l, ∀ x ∈ X.toSet, ∀ u ∈ U.toSet, ∀ σ : Equiv.Perm (Fin 3),
      iteratedFDeriv ℝ 3 (fun z : Vec ℝ n × Vec ℝ m => e.eval z.1 z.2) (x, u)
        (![DynExpr.unitDir l, DynExpr.unitDir k, DynExpr.unitDir j] ∘ σ)
          ∈ Set.Icc (toReal (I.inf 0)) (toReal (I.sup 0)) := by -- --- PROOF ---
  intro I h x hx u hu σ
  simp only [DynExpr.thirdEncloseFloat, Option.mem_def] at h
  split_ifs at h with hall
  obtain rfl := Option.some.inj h
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hall
  obtain ⟨h0, h1, h2, h3⟩ := hall
  have hreg : ∀ {t : DynExpr 𝕋}, t.isRegularCheck p X U = true → t.IsRegularAt x u :=
    fun h => (DynExpr.isRegularCheck_sound h).2 x hx u hu
  -- the value itself, then the three derivatives
  have d0 : ∀ᶠ y in 𝓝 (x, u), iteratedFDeriv ℝ 0 (fun y : Vec ℝ n × Vec ℝ m => e.eval y.1 y.2) y
      ![] = e.eval y.1 y.2 := Eventually.of_forall fun y => iteratedFDeriv_zero_apply _
  have d3 := (DynExpr.aux_succ (hreg h0) (hreg h2) (DynExpr.aux_succ (hreg h0) (hreg h1)
    (DynExpr.aux_succ (hreg h0) (hreg h0) d0 j) k) l).self_of_nhds
  rw [((hreg h0).contDiffAt (k := ⊤)).iteratedFDeriv_comp_perm]
  have hmem := DynExpr.encloseFloat_mem_of_isInDomain (DynExpr.isRegularCheck_sound h3).1 hx hu 0
  exact (congrArg (· ∈ Set.Icc _ _) d3).mpr hmem

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
