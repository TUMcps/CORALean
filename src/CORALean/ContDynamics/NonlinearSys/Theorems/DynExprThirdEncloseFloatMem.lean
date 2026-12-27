module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprThirdEncloseFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIteratedFDerivThree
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
  have d3 := DynExpr.iteratedFDeriv_three (j := j) (k := k) (l := l) (hreg h0) (hreg h1) (hreg h2)
  rw [((hreg h0).contDiffAt (k := ⊤)).iteratedFDeriv_comp_perm]
  have hmem := DynExpr.encloseFloat_mem_of_isInDomain (DynExpr.isRegularCheck_sound h3).1 hx hu 0
  exact (congrArg (· ∈ Set.Icc _ _) d3).mpr hmem

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
