module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr
public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval
public import CORALean.ContSet.HPolytope.Float.HPolytope
public import CORALean.ContSet.HPolytope.Float.Instances

@[expose] public section

/-!
# `GuardRegion`: a guard or an invariant, a polytope or a level set

CORA's guards and invariants are polytopes or level sets. A level set is the states where every
constraint holds, `f(x) = 0` or `f(x) ≤ 0`, the functions given as trees.

## Inputs
* `𝕋` – scalar type
* `n` – dimension

## Output
* the region and the set it stands for
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float ContSetLike

variable {𝕋 : Type} {n : ℕ}


-- ========================================  MAIN TYPE  ========================================= --

/-- A polytope, or the constraints `f(x) = 0` (`true`) and `f(x) ≤ 0` (`false`) of a level set. -/
inductive GuardRegion (𝕋 : Type) [FloatOps 𝕋] (n : ℕ) where
  | polytope (P : HPolytope 𝕋 (Vec 𝕋 n))
  | level (cs : List (DynExpr 𝕋 × Bool))

/-- The states of the region. -/
def GuardRegion.toSet [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] : GuardRegion 𝕋 n → Set (Vec ℝ n)
  | .polytope P => P.toSet
  | .level cs => {x | ∀ c ∈ cs, if c.2 then c.1.eval x (Fin.elim0 : Vec ℝ 0) = 0
      else c.1.eval x (Fin.elim0 : Vec ℝ 0) ≤ 0}

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
