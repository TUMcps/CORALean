module

public import CORALean.ContDynamics.NonlinearSysDT.Definitions.OfDynExpr
public import CORALean.ContDynamics.NonlinearSysDT.Operations.GeneralOutputDynExpr
public import CORALean.ContDynamics.NonlinearSysDT.Theorems.ComputeGOFloatOuterOfEnclosesAt
public import CORALean.ContDynamics.NonlinearSysDT.Theorems.FloatJacModelOfDynExprEnclosesAt

@[expose] public section

/-!
# The general output model of trees holds the real parameters

`computeGOFloat_outer_of_enclosesAt` for the models of the trees: at every time point the nominal
run and the maps of `computeGO` lie in the interval ones. An outer statement.

## Inputs
* `κ` – tuning of the interval functions
* `K` – number of time points
* `f` – trees of the field
* `g` – trees of the output
* `x₀` – initial state
* `u` – input signal
* `dt` – sampling time
* `k` – time point
* `j` – time point of the input

## Hypotheses
* `hk` – `k` is a time point

## Conclusion
* where every tree is certified, the real parameters lie in the interval ones
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m r : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSysDT.generalOutputDynExpr_outer [ToRat 𝕋] {κ K : ℕ} {f : Fin n → DynExpr 𝕋}
    {g : Fin r → DynExpr 𝕋} {x₀ : Vec 𝕋 n} {u : ℕ → Vec 𝕋 m} (dt : ℝ) {k : ℕ} (hk : k < K)
    (j : ℕ) : -- --- CONCL ---
    ∀ F ∈ NonlinearSysDT.generalOutputDynExpr κ f g x₀ u K,
    let G := (NonlinearSysDT.ofDynExpr f g dt).computeGO (toRealVec x₀) fun i => toRealVec (u i)
    G.x k ∈ (F.x k).toSet ∧ G.y k ∈ (F.y k).toSet ∧ G.A k ∈ (F.A k).toSet ∧
      G.B k j ∈ (F.B k j).toSet ∧ G.C k ∈ (F.C k).toSet ∧ G.D k j
        ∈ (F.D k j).toSet := by -- --- PROOF ---
  intro F h
  rw [Option.mem_def] at h
  simp only [NonlinearSysDT.generalOutputDynExpr] at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at hc
  -- the models hold the trees on the boxes of the run up to `k`
  have := NonlinearSysDT.computeGOFloat_outer_of_enclosesAt
    (NonlinearSysDT.ofDynExpr (m := m) f g dt) x₀ u (k := k)
    (fun i hi => NonlinearSysDT.FloatJacModel.ofDynExpr_enclosesAt (hc i (by omega)).1)
    (fun i hi => NonlinearSysDT.FloatJacModel.ofDynExpr_enclosesAt (hc i (by omega)).2) j
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2.1⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
