module

public import CORALean.NN.Definitions.Basic
public import CORALean.NN.Layers.Operations.LineJacobianDoubled
public import CORALean.NN.Operations.LineJacobianDoubledFloat
public import CORALean.NN.Theorems.Basic

@[expose] public section

/-!
# The brackets hold the derivatives of tanh's line

`LineJacobian.doubledFloat` holds `LineJacobian.doubled`.

## Inputs
* `I` – the brackets for the sigmoid's line
* `J` – its derivatives

## Hypotheses
* `h` – the brackets hold them

## Conclusion
* every bracket holds its derivative
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem LineJacobian.Holds.doubledFloat {I : LineJacobian (Bracket 𝕋)} {J : LineJacobian ℝ}
    (h : I.Holds J) : -- --- CONCL ---
    I.doubledFloat.Holds J.doubled := by -- --- PROOF ---
  have h₄ : ∀ {K : Bracket 𝕋} {a : ℝ}, K.Holds a → ((K + K) + (K + K)).Holds (4 * a) := fun h => by
    have := (h.add h).add (h.add h)
    convert this using 1
    ring
  have h₈ : ∀ {K : Bracket 𝕋} {a : ℝ}, K.Holds a →
      ((K + K + (K + K)) + (K + K + (K + K))).Holds (8 * a) := fun h => by
    have := (h₄ h).add (h₄ h)
    convert this using 1
    ring
  exact ⟨h₈ h.1, h₈ h.2.1, h₄ h.2.2.1, h₄ h.2.2.2.1, h₄ h.2.2.2.2.1, h₄ h.2.2.2.2.2⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
