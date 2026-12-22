module

public import CORALean.NN.Layers.Operations.ReluRelaxationUnless
public import CORALean.NN.Layers.Definitions.ReluUnless
public import CORALean.NN.Layers.Theorems.ReluRelaxationEncloses

@[expose] public section

/-!
# The relaxation of a neuron is sound, carried on or not

The line of slope one is the neuron itself; else this is `reluRelaxation_encloses`.

## Inputs
* `p` – whether the neuron is carried on
* `lam` – slope choice for each box

## Hypotheses
* none

## Conclusion
* the relaxation encloses the neuron's function
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem reluRelaxationUnless_encloses (p : Bool) (lam : 𝕋 → 𝕋 → 𝕋) : -- --- CONCL ---
    (reluRelaxationUnless p lam).Encloses (Real.reluUnless p) := by -- --- PROOF ---
  cases p
  · exact ⟨fun hl hu => by
      simpa [reluRelaxationUnless, Real.reluUnless] using (reluRelaxation_encloses lam).sound hl hu⟩
  · exact ⟨fun _ _ => by
      simp [reluRelaxationUnless, Real.reluUnless, toReal_one, toReal_zero]⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
