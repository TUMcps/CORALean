module

public import CORALean.ContDynamics.LinearARX.LinearARX
public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# `LinearARX.withNoise`

The model with the output noise as further inputs: `y(k) = … + v(k)` is the model whose inputs are
`[u; v]` and whose matrix of the current input has the identity appended, CORA's extension of the
inputs by `V`.

## Inputs
* `sys` – ARX system

## Output
* ARX system over the inputs and the noise
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {q m p : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def LinearARX.withNoise (sys : LinearARX 𝕋 q m p) : LinearARX 𝕋 q (m + q) p where
  Abar := sys.Abar
  Bbar := fun j i => Fin.append (sys.Bbar j i) fun l => if j.val = 0 ∧ i = l then one else zero
  dt := sys.dt

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
