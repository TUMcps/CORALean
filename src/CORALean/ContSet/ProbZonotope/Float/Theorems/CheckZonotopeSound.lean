module

public import CORALean.ContSet.ProbZonotope.Float.Operations.CheckZonotope
public import CORALean.ContSet.ProbZonotope.Float.Theorems.CheckGeneratorsSound
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A zonotope that passes the check is the confidence zonotope

## Inputs
* `tol` – tolerance
* `m` – the confidence bound
* `S` – the covariance
* `cm` – center of the means
* `c` – the center or constant
* `Gm` – generators of the means
* `G` – the generators

## Hypotheses
* `h` – the check passes

## Conclusion
* the center and the first generators are those of the means, and the others reach along every
  `l` as `m² lᵀ Σ l` says
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem ProbZonotope.checkZonotope_sound {tol m : ℚ} {S : Matrix (Fin n) (Fin n) ℚ}
    {cm c : Fin n → ℚ} {Gm G : List (Fin n → ℚ)}
    (h : ProbZonotope.checkZonotope tol m S cm Gm c G = true) : -- --- CONCL ---
    c = cm ∧ ∃ F, G = Gm ++ F ∧ ∀ l : Fin n → ℝ,
      |(F.map fun f => (l ⬝ᵥ fun i => (f i : ℝ)) ^ 2).sum -
          (m : ℝ) ^ 2 * (l ⬝ᵥ (S.map (Rat.cast : ℚ → ℝ) *ᵥ l))| ≤
        ((tol * (1 + ∑ i, ∑ j, |m ^ 2 * ((S i j + S j i) / 2)|) : ℚ) : ℝ) *
          (∑ i, |l i|) ^ 2 := by -- --- PROOF ---
  simp only [ProbZonotope.checkZonotope, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, hc⟩, hG⟩, hF⟩ := h
  refine ⟨hc, G.drop Gm.length, ?_, ProbZonotope.checkGenerators_sound hF⟩
  conv_lhs => rw [← List.take_append_drop Gm.length G, hG]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
