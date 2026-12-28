module

public import CORALean.Specification.STL.Operations.TreeInFloat
public import CORALean.Specification.STL.Theorems.TreePolytope2stlFloatSat

@[expose] public section

/-!
# The float `in` describes the rows of the set's polytope

`STL.Tree.inFloat` is `polytope2stlFloat` of the polytope of the set: its tree is satisfied by a
trace exactly when the initial state meets the stored rows of that polytope. How the rows describe
the set is the theorem of the conversion.

## Inputs
* `toPolytope` – conversion of the set
* `S` – set
* `ξ` – trace

## Hypotheses
* none

## Conclusion
* the formula holds iff the initial state meets the rows of the polytope of `S`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float
open scoped BigOperators NNReal

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋] {n : ℕ} {σ : Type}


-- =======================================  MAIN THEOREM  ======================================= --

theorem STL.Tree.sat_inFloat (toPolytope : σ → HPolytope 𝕋 (Vec 𝕋 n)) (S : σ)
    (ξ : ℝ≥0 → Fin n → ℝ) : -- --- CONCL ---
    (STL.Tree.inFloat toPolytope S).toReal.Satisfies ξ ↔
      (∀ i, ∑ j, SoundFloatArithmetic.toReal ((toPolytope S).A i j) * ξ 0 j
        ≤ SoundFloatArithmetic.toReal ((toPolytope S).b i)) ∧
      ∀ i, ∑ j, SoundFloatArithmetic.toReal ((toPolytope S).Ae i j) * ξ 0 j
        = SoundFloatArithmetic.toReal ((toPolytope S).be i) := by -- --- PROOF ---
  -- the formula of the polytope of the set
  exact STL.Tree.sat_polytope2stlFloat (toPolytope S) ξ

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
