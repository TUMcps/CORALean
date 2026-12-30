module

public import CORALean.ContSet.ProbZonotope.Float.Operations.CheckInterval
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
# A box that passes the check holds the confidence set coordinate by coordinate

## Inputs
* `tol` – tolerance
* `m` – the confidence bound
* `S` – the covariance
* `cm` – center of the means
* `lo` – lower bounds
* `hi` – upper bounds
* `Gm` – generators of the means
* `F` – witness generators or function
* `s` – the claimed largest magnitude

## Hypotheses
* `h` – the check passes

## Conclusion
* every bound is near `cm ∓ (Σ |Gm| + Σ |F|)`, `F` reproduces `m² Σ`, and `s` is the largest
  magnitude of the bounds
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

theorem ProbZonotope.checkInterval_sound {tol m : ℚ} {S : Matrix (Fin n) (Fin n) ℚ}
    {cm lo hi : Fin n → ℚ} {Gm F : List (Fin n → ℚ)} {s : Option ℚ}
    (h : ProbZonotope.checkInterval tol m S cm Gm F lo hi s = true) : -- --- CONCL ---
    (∀ i, let rad := (Gm.map fun g => |g i|).sum + (F.map fun g => |g i|).sum
        |lo i - (cm i - rad)| ≤ tol * (1 + rad) ∧ |hi i - (cm i + rad)| ≤ tol * (1 + rad)) ∧
      (∀ v ∈ s, (∀ i, |lo i| ≤ v ∧ |hi i| ≤ v) ∧ ∃ i, |lo i| = v ∨ |hi i| = v) ∧
      ∀ l : Fin n → ℝ, |(F.map fun f => (l ⬝ᵥ fun i => (f i : ℝ)) ^ 2).sum -
          (m : ℝ) ^ 2 * (l ⬝ᵥ (S.map (Rat.cast : ℚ → ℝ) *ᵥ l))| ≤
        ((tol * (1 + ∑ i, ∑ j, |m ^ 2 * ((S i j + S j i) / 2)|) : ℚ) : ℝ) *
          (∑ i, |l i|) ^ 2 := by -- --- PROOF ---
  simp only [ProbZonotope.checkInterval, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, -⟩, hb⟩, hs⟩, hF⟩ := h
  refine ⟨hb, fun v hv => ?_, ProbZonotope.checkGenerators_sound hF⟩
  cases s with
  | none => cases hv
  | some w =>
    obtain rfl := Option.some.inj hv
    simpa using hs

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
