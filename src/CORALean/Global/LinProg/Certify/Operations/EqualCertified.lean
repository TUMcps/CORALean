module

public import CORALean.Global.LinProg.Certify.Operations.ContainedCertified

@[expose] public section

/-!
# Two polytopes equal, by their rows, proved

CORA.cpp's `Polytope::isequal` of two halfspace forms: each lies in the other
(`LinProg.containedCertified`). CORA compares the irredundant rows of full-dimensional sets, which
needs a proof that both are; the inclusions need none and hold for flat sets too.

## Inputs
* `tol` – tolerance, none unless positive
* `P` – the rows of the first polytope
* `S` – the rows of the second polytope

## Output
* whether the two are proved equal, up to `tol`; `false` proves nothing
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether each of the two polytopes is proved to lie in the other. -/
def equalCertified (tol : 𝕋) (P S : HalfspaceRows 𝕋) : Bool :=
  containedCertified tol P S && containedCertified tol S P

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
