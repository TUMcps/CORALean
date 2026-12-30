module

public import CORALean.NN.Layers.Operations.ReluRegionFit
public import CORALean.NN.Layers.Theorems.PolyErrorFitEncloses

@[expose] public section

/-!
# A region's polynomial holds the ReLU

On its region the polynomial of `reluRegionFit` is within its radius of the ReLU.

## Inputs
* `cells` – cells of the error bound
* `pre` – coefficients of the fit
* `l` – lower end
* `u` – upper end
* `t` – a point of the region

## Hypotheses
* `hl` – `t` is above the lower end
* `hu` – `t` is below the upper end

## Conclusion
* the polynomial is within the radius of `max t 0`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- The ReLU lies within the radius of the region's polynomial on the region. -/
theorem reluRegionFit_encloses {cells : ℕ} {pre : Option (Fin (n + 1) → 𝕋)} {l u : 𝕋}
    {t : ℝ} (hl : toReal l ≤ t) (hu : t ≤ toReal u) : -- --- CONCL ---
    ∀ r ∈ reluRegionFit cells pre l u,
      |max t 0 - Real.evalPoly (fun j => toReal (r.2.1 j)) t| ≤ toReal r.2.2 := by -- --- PROOF ---
  intro r hr
  cases pre with
  | some c =>
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact polyErrorFit_encloses (f := .relu) hl hu q hq
  | none =>
    simp only [reluRegionFit] at hr
    split_ifs at hr with h0 h1
    · cases hr
      have : toReal u ≤ 0 := (toReal_le_of_le h0).trans_eq toReal_zero
      simp [Real.evalPoly, toReal_zero, max_eq_right (hu.trans this)]
    · cases hr
      have : 0 ≤ toReal l := toReal_zero.symm.trans_le (toReal_le_of_le h1)
      simp [Real.evalPoly, Fin.sum_univ_two, toReal_zero, toReal_one, max_eq_left (this.trans hl)]
    · simp at hr

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
