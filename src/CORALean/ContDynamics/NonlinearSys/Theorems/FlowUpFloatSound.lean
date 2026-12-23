module

public import CORALean.ContDynamics.NonlinearSys.Operations.FlowUpFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularCheckSound
public import CORALean.ContSet.Interval.Float.Theorems.Basic

@[expose] public section

/-!
# `NonlinearSys.flowUpFloat` bounds the growth of a function along the flow

Every tree is smooth on the boxes, so its range holds its value
(`DynExpr.encloseFloat_mem_of_isInDomain`).

## Inputs
* `p` – tuning of the elementary functions
* `f` – trees of the flow
* `e` – tree of the function of the state
* `X` – box of the states
* `U` – box of the inputs
* `v` – the bound
* `x` – state
* `u` – value of the input in its box

## Hypotheses
* `hv` – the bound is the one computed
* `hx` – the state lies in its box
* `hu` – the input lies in its box

## Conclusion
* the trees are smooth at the state and the input, and the growth is at most the bound
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.flowUpFloat_sound {p : ℕ} {f : Fin n → DynExpr 𝕋} {e : DynExpr 𝕋}
    {X : Interval (Vec 𝕋 n)} {U : Interval (Vec 𝕋 m)} {v : 𝕋}
    (hv : v ∈ NonlinearSys.flowUpFloat p f e X U) {x : Vec ℝ n} {u : Vec ℝ m} (hx : x ∈ X.toSet)
    (hu : u ∈ U.toSet) : -- --- CONCL ---
    e.IsRegularAt x (Fin.elim0 : Vec ℝ 0) ∧
      (∀ j : Fin n, (e.diff n j).IsRegularAt x (Fin.elim0 : Vec ℝ 0) ∧ (f j).IsRegularAt x u) ∧
      ∑ j : Fin n, (e.diff n j).eval x (Fin.elim0 : Vec ℝ 0) * (f j).eval x u
        ≤ toReal v := by -- --- PROOF ---
  simp only [NonlinearSys.flowUpFloat, Interval.materialise_eq, Option.mem_def,
    Option.ite_none_right_eq_some, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, Option.some.injEq] at hv
  obtain ⟨⟨hh, hall⟩, rfl⟩ := hv
  have h0 : (Fin.elim0 : Vec ℝ 0) ∈ (Interval.point (Fin.elim0 : Vec 𝕋 0)).toSet :=
    fun i => i.elim0
  refine ⟨(DynExpr.isRegularCheck_sound hh).2 _ hx _ h0, fun j =>
    ⟨(DynExpr.isRegularCheck_sound (hall j).1).2 _ hx _ h0,
      (DynExpr.isRegularCheck_sound (hall j).2).2 _ hx _ hu⟩, ?_⟩
  -- each product lies in the product of the ranges
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_le_sumUp _)
  exact (Interval.mem_vec_iff.mp (Interval.times_outer _ _ (Set.mul_mem_mul
    (DynExpr.encloseFloat_mem_of_isInDomain (DynExpr.isRegularCheck_sound (hall j).1).1 hx h0)
    (DynExpr.encloseFloat_mem_of_isInDomain (DynExpr.isRegularCheck_sound (hall j).2).1 hx hu)))
      0).2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
