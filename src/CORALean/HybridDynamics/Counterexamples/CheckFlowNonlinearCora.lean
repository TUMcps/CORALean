module

public import CORALean.Global.Tensor
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-!
# CORA's `checkFlow` for a nonlinear flow drops sets that runs leave through the guard

CORA's `@location/checkFlow.m` at a hyperplane guard `{x | c·x = d}` and a flow `ẋ = f(x)`, with the
exact supremum of the flow along `c`. The center of the first set orients `c` (`aux_adaptGuard`).

* The flow `(1, 0)`, the invariant `x₁ ≤ 1, x₂ ≤ 0`, the guard `x₁ = 1` and the box
  `[0.8, 1] × [-0.1, 0.3]`: its center violates the other row, so `c` is turned inward and the box
  dropped, although a run in it meets the guard. `GuardRegion.inwardFloat` orients by the rows.
* The flow `(0, 1)`: a run slides along the guard and may jump at any time, but the supremum is zero
  and the set dropped. `GuardRegion.inwardFloat` drops below zero only.

## Inputs
* none

## Hypotheses
* none

## Conclusion
* both sets are dropped, and a run that stays in the invariant and in the set for a positive time
  ends on the guard
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix

variable {n : ℕ}


-- The model: CORA's code as printed, kept only to be refuted.
/-- Whether CORA's `checkFlow` keeps the set `R`: `x₁` is the center of the first reach set, `inv`
the invariant, `c·x = d` the guard with a unit normal and `f` the flow. -/
def Location.checkFlowNonlinearCora (inv : Set (Vec ℝ n)) (f : Vec ℝ n → Vec ℝ n) (c : Vec ℝ n)
    (d : ℝ) (x₁ : Vec ℝ n) (R : Set (Vec ℝ n)) : Prop :=
  open Classical in
  -- the normal turned out of the invariant, by the center of the first set
  let s : ℝ := if (x₁ ∈ inv ↔ c ⬝ᵥ x₁ ≤ d) then 1 else -1
  -- the supremum of the flow along it, over the projected set, is above zero
  ∃ x ∈ R, 0 < s * (c ⬝ᵥ f (x - (c ⬝ᵥ x - d) • c))


-- =======================================  MAIN THEOREM  ======================================= --

theorem Location.checkFlowNonlinearCora_drops_jump_counterexample : -- --- CONCL ---
    let c : Vec ℝ 2 := ![1, 0]
    let inv : Set (Vec ℝ 2) := {x | x 0 ≤ 1 ∧ x 1 ≤ 0}
    -- 1. the orientation by the center of the first set
    (let f : Vec ℝ 2 → Vec ℝ 2 := fun _ => ![1, 0]
      let R : Set (Vec ℝ 2) := {x | |x 0 - 9 / 10| ≤ 1 / 10 ∧ |x 1 - 1 / 10| ≤ 1 / 5}
      ¬ Location.checkFlowNonlinearCora inv f c 1 ![9 / 10, 1 / 10] R ∧
        ∃ x : ℝ → Vec ℝ 2, (∀ t ∈ Set.Icc (0 : ℝ) (1 / 20), HasDerivAt x (f (x t)) t ∧ x t ∈ inv ∧
          x t ∈ R) ∧ c ⬝ᵥ x (1 / 20) = 1) ∧
    -- 2. the drop where the supremum is zero
    (let f : Vec ℝ 2 → Vec ℝ 2 := fun _ => ![0, 1]
      let R : Set (Vec ℝ 2) := {x | x 0 = 1 ∧ |x 1 + 1 / 2| ≤ 1 / 2}
      ¬ Location.checkFlowNonlinearCora inv f c 1 ![1, -(1 / 2)] R ∧
        ∃ x : ℝ → Vec ℝ 2, (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt x (f (x t)) t ∧ x t ∈ inv ∧
          x t ∈ R) ∧ c ⬝ᵥ x 1 = 1) := by -- --- PROOF ---
  -- a run along a constant flow
  have hrun : ∀ (a v : Vec ℝ 2) (t : ℝ), HasDerivAt (fun t : ℝ => a + t • v) v t := fun a v t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add a
  refine ⟨⟨?_, fun t => ![19 / 20, -(1 / 20)] + t • ![1, 0], fun t ht => ⟨hrun _ _ t, ?_, ?_⟩, ?_⟩,
    ⟨?_, fun t => ![1, -1] + t • ![0, 1], fun t ht => ⟨hrun _ _ t, ?_, ?_⟩, ?_⟩⟩
  -- 1. the center is below the hyperplane but not in the invariant
  · rintro ⟨x, -, hx⟩
    norm_num [dotProduct, Fin.sum_univ_two] at hx
  · constructor
    · simp; linarith [ht.2]
    · simp
  · constructor <;> simp only [Pi.add_apply, Pi.smul_apply, cons_val_zero, cons_val_one,
      smul_eq_mul, abs_le] <;> constructor <;> linarith [ht.1, ht.2]
  · norm_num [dotProduct, Fin.sum_univ_two]
  -- 2. the flow along the normal is zero
  · rintro ⟨x, -, hx⟩
    norm_num [dotProduct, Fin.sum_univ_two] at hx
  · constructor
    · simp
    · simp; linarith [ht.2]
  · constructor
    · simp
    · simp only [Pi.add_apply, Pi.smul_apply, cons_val_one, cons_val_zero, smul_eq_mul, abs_le]
      constructor <;> linarith [ht.1, ht.2]
  · norm_num [dotProduct, Fin.sum_univ_two]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
