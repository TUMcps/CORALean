module

public import CORALean.ContSet.Zonotope.Float.Operations.Basic

@[expose] public section

/-!
# The matrices with the constant input as a last state

`x' = M x + u` is the linear system `z' = [M u; 0 0] z` of `z = (x, 1)`. So a constant input that
shares the parameters of the matrix is part of the matrix.

## Inputs
* `Z` – matrix zonotope of the matrices `[M u]`

## Output
* the set of the matrices `[M u; 0 0]`
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The matrices `[M u; 0 0]` of a set of matrices `[M u]`. -/
def LinParamSys.extendMatFloat (Z : Zonotope (Mat 𝕋 n (n + 1))) :
    Zonotope (Mat 𝕋 (n + 1) (n + 1)) :=
  let row := fun M : Mat 𝕋 n (n + 1) => (Fin.append M fun _ : Fin 1 => fun _ => zero :
    Mat 𝕋 (n + 1) (n + 1))
  ⟨Z.h, row Z.c, fun k => row (Z.G k), ⟨row Z.I_error.inf, row Z.I_error.sup⟩⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
