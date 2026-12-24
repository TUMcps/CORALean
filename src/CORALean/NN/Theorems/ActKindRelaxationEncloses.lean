module

public import CORALean.NN.Operations.ActKindRelaxation
public import CORALean.NN.Layers.Theorems.ReluRelaxationEncloses
public import CORALean.NN.Layers.Theorems.SigmoidSecantRelaxationEncloses
public import CORALean.NN.Layers.Theorems.TanhSecantRelaxationEncloses

@[expose] public section

/-!
# The relaxation of a layer's activation encloses it

The line of `ActKind.relaxation` with its error holds the exact activation on every box, and where
there is no line the activation is the identity.

## Inputs
* `act` – the activation

## Hypotheses
* none

## Conclusion
* its relaxation encloses `act.apply`, and without one `act.apply` is the identity
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The margin `2⁻⁴⁸` is nonnegative. -/
private theorem ActKind.aux_margin : (0 : ℝ) ≤ toReal (halfPow 48 one : 𝕋) := by
  rw [toReal_halfPow, toReal_one]
  positivity


-- =======================================  MAIN THEOREM  ======================================= --

theorem ActKind.relaxation_encloses (act : ActKind) : -- --- CONCL ---
    (∀ R : Relaxation 𝕋, act.relaxation = some R → R.Encloses act.apply) ∧
      (act.relaxation (𝕋 := 𝕋) = none → ∀ x, act.apply x = x) := by -- --- PROOF ---
  cases act with
  | identity => exact ⟨fun _ h => (Option.some_ne_none _ h.symm).elim, fun _ _ => rfl⟩
  | relu =>
    refine ⟨fun R h => ?_, fun h => (Option.some_ne_none _ h).elim⟩
    obtain rfl := Option.some.inj h
    exact reluRelaxation_encloses reluSlope
  | sigmoid k =>
    refine ⟨fun R h => ?_, fun h => (Option.some_ne_none _ h).elim⟩
    obtain rfl := Option.some.inj h
    exact sigmoidSecantRelaxation_encloses k ActKind.aux_margin
  | tanh k =>
    refine ⟨fun R h => ?_, fun h => (Option.some_ne_none _ h).elim⟩
    obtain rfl := Option.some.inj h
    exact tanhSecantRelaxation_encloses k ActKind.aux_margin

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
