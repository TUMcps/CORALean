module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprDiffHasDerivAt
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEncloseFloatMemOfIsInDomain
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularAtContDiffAt
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularCheckSound
public import CORALean.ContDynamics.NonlinearSysDT.Definitions.FloatJacModelEnclosesAt
public import CORALean.ContDynamics.NonlinearSysDT.Operations.FloatJacModelOfDynExpr
public import CORALean.ContDynamics.NonlinearSysDT.Operations.IsRegularOn
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section

/-!
# The float model of smooth trees holds on the boxes

Where every tree and every derivative tree passes the check, the boxes hold the values of the trees
and their Jacobians: an entry is the derivative along a unit vector, which the derivative tree
gives (`DynExpr.hasDerivAt_eval_line`).

## Inputs
* `p` – tuning of the interval functions
* `f` – trees
* `X` – state box
* `U` – input box

## Hypotheses
* `h` – trees are certified smooth on the boxes

## Conclusion
* model encloses the trees and their Jacobians on the boxes
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m r : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of the Jacobian is the derivative along a unit vector. -/
private theorem aux_jacobianMat_apply {k : ℕ} {g : Vec ℝ k → Vec ℝ r} {x : Vec ℝ k}
    (hg : DifferentiableAt ℝ g x) {i : Fin r} {j : Fin k} {d : ℝ}
    (h : HasDerivAt (fun s : ℝ => g (x + s • Pi.single j 1) i) d 0) :
    jacobianMat g x i j = d := by
  have h1 : HasDerivAt (fun s : ℝ => g (x + s • Pi.single j 1))
      (fderiv ℝ g x (Pi.single j 1)) 0 := hg.hasFDerivAt.hasLineDerivAt _
  rw [jacobianMat, LinearMap.toMatrix'_apply]
  exact (hasDerivAt_pi.1 h1 i).unique h

/-- The derivative tree of a variable gives the entry of the Jacobian. -/
private theorem aux_jac_entry {f : Fin r → DynExpr 𝕋} {x : Vec ℝ n} {u : Vec ℝ m}
    (h : ∀ i, (f i).IsRegularAt x u) (i : Fin r) : -- --- CONCL ---
    (∀ j, jacobianMat (fun x' => fun i => (f i).eval x' u) x i j
        = ((f i).diff n (Fin.castAdd m j)).eval x u)
      ∧ ∀ j, jacobianMat (fun u' => fun i => (f i).eval x u') u i j
        = ((f i).diff n (Fin.natAdd n j)).eval x u := by -- --- PROOF ---
  -- the trees are differentiable in the state and in the input
  have hd : ∀ i, DifferentiableAt ℝ (fun z : Vec ℝ n × Vec ℝ m => (f i).eval z.1 z.2) (x, u) :=
    fun i => ((h i).contDiffAt (k := 1)).differentiableAt (by simp)
  have hX : DifferentiableAt ℝ (fun x' => fun i => (f i).eval x' u) x :=
    differentiableAt_pi.2 fun i => DifferentiableAt.comp (𝕜 := ℝ)
      (g := fun z : Vec ℝ n × Vec ℝ m => (f i).eval z.1 z.2) x (hd i)
      (differentiableAt_id.prodMk (differentiableAt_const u))
  have hU : DifferentiableAt ℝ (fun u' => fun i => (f i).eval x u') u :=
    differentiableAt_pi.2 fun i => DifferentiableAt.comp (𝕜 := ℝ)
      (g := fun z : Vec ℝ n × Vec ℝ m => (f i).eval z.1 z.2) u (hd i)
      ((differentiableAt_const x).prodMk differentiableAt_id)
  -- the derivative of a tree along a unit vector is its derivative tree
  have hl := fun (dx : Vec ℝ n) (du : Vec ℝ m) => DynExpr.hasDerivAt_eval_line (e := f i) (x := x)
    (dx := dx) (u := u) (du := du) (t := 0) (by simpa using h i)
  constructor <;> intro j
  · refine aux_jacobianMat_apply hX ?_
    have := hl (Pi.single j 1) 0
    simp only [smul_zero, add_zero, zero_smul] at this
    refine this.congr_deriv ?_
    rw [Fin.sum_univ_add]
    simp [Pi.single_apply]
  · refine aux_jacobianMat_apply hU ?_
    have := hl 0 (Pi.single j 1)
    simp only [smul_zero, add_zero, zero_smul] at this
    refine this.congr_deriv ?_
    rw [Fin.sum_univ_add]
    simp [Pi.single_apply]


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSysDT.FloatJacModel.ofDynExpr_enclosesAt [ToRat 𝕋] {p : ℕ}
    {f : Fin r → DynExpr 𝕋} {X : Interval (Vec 𝕋 n)} {U : Interval (Vec 𝕋 m)}
    (h : NonlinearSysDT.isRegularOn p f X U = true) : -- --- CONCL ---
    (NonlinearSysDT.FloatJacModel.ofDynExpr p f).EnclosesAt
      (fun x u i => (f i).eval x u) X U := by -- --- PROOF ---
  simp only [NonlinearSysDT.isRegularOn, Interval.materialise_eq, List.all_eq_true,
    List.mem_finRange, true_imp_iff, Bool.and_eq_true] at h
  -- a tree that passes the check has its value in its box
  have hm : ∀ {e : DynExpr 𝕋}, e.isRegularCheck p X U = true → ∀ x ∈ X.toSet, ∀ u ∈ U.toSet,
      toReal ((e.encloseFloat p X U).inf 0) ≤ e.eval x u
        ∧ e.eval x u ≤ toReal ((e.encloseFloat p X U).sup 0) := fun he x hx u hu =>
    DynExpr.encloseFloat_mem_of_isInDomain (DynExpr.isRegularCheck_sound he).1 hx hu 0
  have hj := fun x hx u hu => aux_jac_entry (f := f) (x := x) (u := u)
    fun i => (DynExpr.isRegularCheck_sound (h i).1).2 x hx u hu
  refine ⟨fun x hx u hu => ?_, fun x hx u hu => ?_, fun x hx u hu => ?_⟩
  · simp only [NonlinearSysDT.FloatJacModel.ofDynExpr, Interval.materialise_eq]
    exact fun i => hm (h i).1 x hx u hu
  · simp only [NonlinearSysDT.FloatJacModel.ofDynExpr, Interval.materialise_eq,
      Interval.materialiseMat_eq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
    refine Interval.mem_mat_iff.2 fun i j => ?_
    rw [(hj x hx u hu i).1 j]
    exact hm ((h i).2 _) x hx u hu
  · simp only [NonlinearSysDT.FloatJacModel.ofDynExpr, Interval.materialise_eq,
      Interval.materialiseMat_eq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
    refine Interval.mem_mat_iff.2 fun i j => ?_
    rw [(hj x hx u hu i).2 j]
    exact hm ((h i).2 _) x hx u hu

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
