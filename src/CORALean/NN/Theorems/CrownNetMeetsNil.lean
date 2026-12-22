module

public import CORALean.NN.Definitions.CrownNetMeets

@[expose] public section

/-!
# Every input lies in the node without splits

A node of the branch and bound of ReLU splits puts the neurons of its splits on a side of zero; the
node with none holds every input.

## Inputs
* `F` – the chain
* `x` – a point of the input space

## Hypotheses
* none

## Conclusion
* the input lies in the node
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.meets_nil (F : CrownNet 𝕋 n k) (x : Vec ℝ n) : -- --- CONCL ---
    F.Meets [] x := by -- --- PROOF ---
  induction F with
  | nil => trivial
  | linear W b rest ih => exact ih _
  | split m rest ih => exact ih _
  | act p l u sl bl su bu rest ih => exact ⟨fun i => ⟨by simp, by simp⟩, ih _⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
