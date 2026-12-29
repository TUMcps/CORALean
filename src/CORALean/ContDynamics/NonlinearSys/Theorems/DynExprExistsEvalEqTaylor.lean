module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprDiffHasDerivAt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# The second-order expansion of an expression tree with a Lagrange remainder

## Inputs
* `e` – expression tree
* `x` – state of the first point
* `x'` – state of the second point
* `u` – input of the first point
* `u'` – input of the second point

## Hypotheses
* `he` – regular on the segment
* `hd` – derivatives regular on the segment

## Conclusion
* the value is the expansion at the other point, the second derivatives at a point between
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The second-order expansion on `[0, 1]` with a Lagrange remainder, by Rolle's theorem twice. -/
private theorem aux_taylor {g G₁ G₂ : ℝ → ℝ} (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (G₁ s) s)
    (hG : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G₁ (G₂ s) s) : -- --- CONCL ---
    ∃ c ∈ Set.Icc (0 : ℝ) 1, g 1 = g 0 + G₁ 0 + G₂ c / 2 := by -- --- PROOF ---
  set K := g 1 - g 0 - G₁ 0
  -- 1. `φ = g - g 0 - G₁ 0 s - K s²` vanishes at both ends, so `φ'` at some `s₁ ∈ (0, 1)`
  have hφ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => g s - g 0 - G₁ 0 * s - K * s ^ 2)
      (G₁ s - G₁ 0 - K * (2 * s)) s := fun s hs =>
    ((((hg s hs).sub_const (g 0)).sub ((hasDerivAt_id s).const_mul (G₁ 0))).sub
      ((hasDerivAt_pow 2 s).const_mul K)).congr_deriv (by simp)
  obtain ⟨s₁, hs₁, h₁⟩ := exists_hasDerivAt_eq_zero
    (f' := fun s => G₁ s - G₁ 0 - K * (2 * s)) zero_lt_one
    (fun s hs => (hφ s hs).continuousAt.continuousWithinAt) (by simp [K])
    (fun s hs => hφ s (Set.Ioo_subset_Icc_self hs))
  -- 2. `ψ = G₁ - G₁ 0 - 2 K s` vanishes at `0` and `s₁`, so `ψ' = G₂ - 2K` at some `c`
  have hψ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => G₁ s - G₁ 0 - K * (2 * s)) (G₂ s - K * 2) s := fun s hs =>
    (((hG s hs).sub_const (G₁ 0)).sub (((hasDerivAt_id s).const_mul 2).const_mul K)).congr_deriv
      (by simp)
  obtain ⟨c, hc, h₂⟩ := exists_hasDerivAt_eq_zero (f' := fun s => G₂ s - K * 2) hs₁.1
    (fun s hs => (hψ s ⟨hs.1, hs.2.trans hs₁.2.le⟩).continuousAt.continuousWithinAt)
    (by simp; linarith) (fun s hs => hψ s ⟨hs.1.le, hs.2.le.trans hs₁.2.le⟩)
  refine ⟨c, ⟨hc.1.le, (hc.2.trans hs₁.2).le⟩, ?_⟩
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.exists_eval_eq_taylor {e : DynExpr 𝕋} {x x' : Vec ℝ n} {u u' : Vec ℝ m}
    (he : ∀ s ∈ Set.Icc (0 : ℝ) 1, e.IsRegularAt (x' + s • (x - x')) (u' + s • (u - u')))
    (hd : ∀ v : Fin (n + m), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (e.diff n v).IsRegularAt (x' + s • (x - x')) (u' + s • (u - u'))) : -- --- CONCL ---
    ∃ c ∈ Set.Icc (0 : ℝ) 1, e.eval x u = e.eval x' u'
      + ∑ v : Fin (n + m), (e.diff n v).eval x' u' * Fin.append (x - x') (u - u') v
      + (∑ v : Fin (n + m), (∑ w : Fin (n + m), ((e.diff n v).diff n w).eval
          (x' + c • (x - x')) (u' + c • (u - u')) * Fin.append (x - x') (u - u') w)
            * Fin.append (x - x') (u - u') v) / 2 := by -- --- PROOF ---
  obtain ⟨c, hc, h⟩ := aux_taylor (g := fun s => e.eval (x' + s • (x - x')) (u' + s • (u - u')))
    (fun s hs => DynExpr.hasDerivAt_eval_line (he s hs))
    (fun s hs => HasDerivAt.fun_sum fun v _ =>
      ((DynExpr.hasDerivAt_eval_line (hd v s hs)).mul_const _))
  refine ⟨c, hc, ?_⟩
  simpa using h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
