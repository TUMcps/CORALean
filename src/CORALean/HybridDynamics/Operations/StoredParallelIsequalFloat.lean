module

public import CORALean.HybridDynamics.Operations.Basic

@[expose] public section

/-!
# `isequal` of parallel hybrid automata

CORA.cpp's `ParallelHybridAutomaton::isequal`: the same bindings of the inputs, and as many
components, equal one by one in their order.

## Inputs
* `tol` – tolerance, none unless positive
* `binds` – the bindings of the inputs of both automata
* `a` – the components of the first automaton, each as its locations
* `b` – the components of the second automaton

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

def StoredLocation.isequalParallelFloat (tol : 𝕋)
    (binds : List (List (ℕ × ℕ)) × List (List (ℕ × ℕ)))
    (a b : List (List (StoredLocation 𝕋))) : Bool :=
  binds.1 == binds.2 && a.length == b.length &&
    (a.zip b).all fun p => StoredLocation.isequalListFloat tol p.1 p.2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
