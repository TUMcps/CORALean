module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.InvFactorialBoundsFloat
public import CORALean.ContSet.Zonotope.Float.Operations.MatPlus
public import CORALean.ContSet.Zonotope.Float.Operations.MatSmul
public import CORALean.ContSet.Zonotope.Float.Operations.Mpower

@[expose] public section

/-!
# The partial sum of the exponential series of a matrix zonotope as CORA.cpp adds it

The identity, then the powers `M^i` scaled by `1 / i!` one after the other [1, Sec. 3.1].

## Inputs
* `M` – matrix zonotope

## Output
* the partial sum up to the order given last

## References

* [1] [M. Althoff, B. H. Krogh and O. Stursberg. "Analyzing Reachability of Linear Dynamic Systems
      with Parametric Uncertainties". Modeling, Design, and Simulation of Systems with
      Uncertainties,
      2011.](../../../../../../references/2011/althoff-reachability-parametric-uncertainties.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The partial sum up to order `η`, the earlier terms' generators first. -/
def MatExp.expMatZonoPartialSum (M : Zonotope (Mat 𝕋 n n)) : ℕ → Zonotope (Mat 𝕋 n n)
  | 0 => M.mpower 0
  | k + 1 => Zonotope.matPlus (MatExp.expMatZonoPartialSum M k)
      (Zonotope.matSmul (MatExp.invFactorialBounds (k + 1)).inf
        (MatExp.invFactorialBounds (k + 1)).sup (M.mpower (k + 1)))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
