module

public import CORALean.ContDynamics.NonlinearSysDT.Operations.SimulateDynExpr
public import CORALean.Global.LinProg.Certify.Operations.RefutesBox

@[expose] public section

/-!
# The certificate of a falsified run of a discrete-time system

CORA.cpp's `falsify` finds a start state and an input per step by simulation. The boxes of
`simulateDynExpr` hold that run; the output's box at step `k` must violate the specification.

## Inputs
* `κ` – depth of the elementary functions
* `f` – trees of the system
* `g` – trees of the output
* `H` – the rows of the specification's set
* `isUnsafe` – whether the set is to be avoided, else it is the safe one
* `x₀` – start state
* `u` – input of every step
* `k` – the step

## Output
* whether the run is proved to violate the specification at step `k`
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m r : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def NonlinearSysDT.falsifyDynExpr (κ : ℕ) (f : Fin n → DynExpr 𝕋) (g : Fin r → DynExpr 𝕋)
    (H : HalfspaceRows 𝕋) (isUnsafe : Bool) (x₀ : Vec 𝕋 n) (u : ℕ → Vec 𝕋 m) (k : ℕ) : Bool :=
  (NonlinearSysDT.simulateDynExpr κ f g x₀ u (k + 1)).any fun L =>
    L[k]?.any fun b =>
      H.refutesBox isUnsafe (fun i => ToRat.toRat (b.2.inf i)) fun i => ToRat.toRat (b.2.sup i)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
