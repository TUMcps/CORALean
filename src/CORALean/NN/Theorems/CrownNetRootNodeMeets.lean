module

public import CORALean.NN.Operations.CrownNetRootNode
public import CORALean.NN.Definitions.CrownNetMeets

@[expose] public section

/-!
# Every input lies in the root

## Inputs
* `F` – the chain
* `x₀` – the box's center
* `x` – a point of the input space

## Hypotheses
* none

## Conclusion
* the input lies in the root's node
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k K : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A node without splits holds every input. -/
private theorem CrownNet.aux_root {n k : ℕ} (F : CrownNet 𝕋 n k) (x : Vec ℝ n) : -- --- CONCL ---
    F.Meets (F.startSlopes.map (·.map fun _ => 0)) x := by -- --- PROOF ---
  induction F with
  | nil => trivial
  | linear W b rest ih => exact ih _
  | split m rest ih => exact ih _
  | act p l u sl bl su bu rest ih =>
    refine ⟨fun i => ?_, ih _⟩
    simp only [CrownNet.startSlopes, List.map_cons, List.headD_cons]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases (Array.ofFn _)[i.val]? <;> simp


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.rootNode_meets (F : CrownNet 𝕋 n k) (x₀ : Vec 𝕋 n) (x : Vec ℝ n) :
    F.Meets (F.rootNode (K := K) x₀).signs x :=
  CrownNet.aux_root F x

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
