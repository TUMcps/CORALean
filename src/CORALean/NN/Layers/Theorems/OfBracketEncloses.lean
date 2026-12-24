module

public import CORALean.NN.Layers.Operations.PolyRelaxationOfBracket
public import CORALean.NN.Layers.Operations.BracketError
public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.NN.Layers.Theorems.AbsSubShiftConstLe

@[expose] public section

/-!
# A recentered bracket is a sound relaxation

What the bracket buys, and the only place `σ` appears: the recentered fit encloses it wherever
the two ends did. The fit is free and the bracket owes everything.

## Inputs
* `c` – fit coefficients for each box
* `lo` – lower end of the error bracket
* `hi` – upper end of the error bracket

## Hypotheses
* `hb` – the bracket contains the activation minus the fit

## Conclusion
* the recentered relaxation is sound for the activation
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       04-September-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {σ : ℝ → ℝ} {m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyRelaxation.ofBracket_encloses {c : 𝕋 → 𝕋 → Fin (m + 1) → 𝕋} {lo hi : 𝕋 → 𝕋 → 𝕋}
    (hb : ∀ (l u : 𝕋) (t : ℝ), toReal l ≤ t → t ≤ toReal u →
      toReal (lo l u) ≤ σ t - Real.evalPoly (fun k => toReal (c l u k)) t
        ∧ σ t - Real.evalPoly (fun k => toReal (c l u k)) t ≤ toReal (hi l u)) : -- --- CONCL ---
    (PolyRelaxation.ofBracket c lo hi).Encloses σ := by -- --- PROOF ---
  refine ⟨fun {l u t} hl hu => ?_⟩
  obtain ⟨h1, h2⟩ := hb l u t hl hu
  exact abs_sub_shiftConst_le (c l u) h1 h2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
