module

public import CORALean.NN.Definitions.CrownBab
public import CORALean.NN.Operations.CrownNetStartSlopes

@[expose] public section

/-!
# The root of the branch and bound with CROWN's bound

No neuron is split, the slopes are CROWN's and the multipliers zero; its rows have no bounds yet.

## Inputs
* `F` – the chain
* `x` – the box's center

## Output
* the root's node
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k K : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.rootNode (F : CrownNet 𝕋 n k) (x : Vec 𝕋 n) : CrownBab.Node 𝕋 n K :=
  let zeros := F.startSlopes.map (·.map fun _ => zero)
  let row : CrownBab.Row 𝕋 n := ⟨zero, F.startSlopes, zeros, Vector.ofFn x, [], [], []⟩
  ⟨F.startSlopes.map (·.map fun _ => 0),
    Vector.ofFn fun _ => zero, Vector.ofFn fun _ => row, none⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
