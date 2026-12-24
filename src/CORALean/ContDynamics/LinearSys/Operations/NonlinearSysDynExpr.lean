module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr
public import CORALean.Global.Tensor

@[expose] public section

/-!
# A linear system as expression trees

CORA's `linearSys/nonlinearSys` as CORA.cpp builds it: row `i` is `((0 + a_i0 x_0) + a_i1 x_1) +
…`, the state as symbols. Without inputs and output matrix, which the conversion refuses.

## Inputs
* `A` – state matrix
* `i` – row

## Output
* tree of the row
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {𝕋 : Type} {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The trees of `A x`, every row summed from the first term on as CORA.cpp's symbolic states. -/
def LinearSys.nonlinearSysDynExpr (A : Mat 𝕋 n n) (i : Fin n) : DynExpr 𝕋 :=
  (List.finRange n).foldl (fun acc j => .add acc (.mul (.const (A i j)) (.x j))) .zero

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
