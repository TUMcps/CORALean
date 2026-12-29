module

public import CORALean.HybridDynamics.Operations.StoredTransitionIsequalFloat

@[expose] public section

/-!
# `isequal` of locations

CORA.cpp's `Location::isequal` for a linear flow and halfspace regions: the invariants equal as
sets, the matrices of the flows equal, and for every transition of the first location one of its own
in the second, the first one left that is equal.

## Inputs
* `tol` – tolerance, none unless positive
* `a` – the first location
* `b` – the second location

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


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether every transition of the first list takes one of its own of the second, none left. -/
@[step_of StoredLocation.isequalFloat]
def StoredLocation.step_matched (tol : 𝕋) :
    List (StoredTransition 𝕋) → List (StoredTransition 𝕋) → Bool
  | [], ts => ts.isEmpty
  | t :: ts, us => match us.findIdx? (t.isequalFloat tol) with
    | some j => step_matched tol ts (us.eraseIdx j)
    | none => false


-- =====================================  MAIN DEFINITION  ====================================== --

def StoredLocation.isequalFloat (tol : 𝕋) (a b : StoredLocation 𝕋) : Bool :=
  LinProg.equalCertified tol a.invariant b.invariant && a.flow.isequalFloat tol b.flow &&
    StoredLocation.step_matched tol a.transitions b.transitions

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
