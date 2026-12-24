module

public import CORALean.ContSet.HPolytope.Float.Operations.Basic

@[expose] public section

/-!
# A polytope with a single hyperplane as equality

CORA's `representsa(P, 'conHyperplane')` without a tolerance: the only equality row is not zero, or
there is no equality row and two inequality rows are opposite, `a x <= b` and `-a x <= -b`, and not
zero. CORA.cpp compares normalized rows up to `tol`. `false` proves nothing.

## Inputs
* `P` – polytope

## Output
* `true` only for a hyperplane met with inequalities
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- One nonzero equality row, or one inequality row with its opposite. -/
def HPolytope.representsaConHyperplane (P : HPolytope 𝕋 (Vec 𝕋 n)) : Bool :=
  let same : 𝕋 → 𝕋 → Bool := fun a b => le a b && le b a
  let nonzero : Vec 𝕋 n → Bool := fun a =>
    (List.finRange n).any fun k => ltStrict FloatOps.zero (a k) || ltStrict (a k) FloatOps.zero
  -- no error box and no slack, then one equality row, or an inequality row and its opposite
  P.isErrFree &&
    (P.me == 1 && (List.finRange P.me).all (fun i => nonzero (P.Ae i)) ||
      P.me == 0 && (List.finRange P.m).any fun i => nonzero (P.A i) &&
        (List.finRange P.m).any fun j => same (P.b j) (neg (P.b i)) &&
          (List.finRange n).all fun k => same (P.A j k) (neg (P.A i k)))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
