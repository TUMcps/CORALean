module

public import CORALean.HybridDynamics.Operations.StoredFieldsIsequalFloat
public import CORALean.Global.LinProg.Certify.Operations.EqualCertified

@[expose] public section

/-!
# `isequal` of transitions

CORA.cpp's `Transition::isequal` for an affine reset and a halfspace guard: the same target and
label, the matrices of the resets equal, the guards proved equal as sets (`LinProg.equalCertified`).

## Inputs
* `tol` – tolerance, none unless positive
* `a` – the first transition
* `b` – the second transition

## Output
* whether the two are equal; `false` proves nothing
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def StoredTransition.isequalFloat (tol : 𝕋) (a b : StoredTransition 𝕋) : Bool :=
  a.target == b.target && a.label == b.label &&
    a.reset.isequalFloat tol b.reset && LinProg.equalCertified tol a.guard b.guard

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
