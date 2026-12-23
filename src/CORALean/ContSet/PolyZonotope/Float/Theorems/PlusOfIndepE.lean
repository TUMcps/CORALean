module

public import CORALean.ContSet.PolyZonotope.Float.Operations.OfZonotope
public import CORALean.ContSet.PolyZonotope.Float.Operations.Plus

@[expose] public section

/-!
# Adding independent generators keeps the exponents

A zonotope as a polynomial zonotope has neither factors nor dependent generators, so the exponent
matrix of the sum is that of the first summand.

## Inputs
* `P` – polynomial zonotope
* `Z` – zonotope

## Hypotheses
* none

## Conclusion
* the exponent matrices agree
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {m n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- The sum with a zonotope has the exponents of the polynomial zonotope. -/
theorem PolyZonotope.plus_ofIndep_E (P : PolyZonotope (Vec 𝕋 n))
    (Z : Zonotope (Vec 𝕋 n)) : -- --- CONCL ---
    (P.plus Z.ofIndep).E = P.E := by -- --- PROOF ---
  have key : ∀ (k : Fin P.p) (l : Fin P.h), Real.PolyZonotope.plusE P.E (Zonotope.ofIndep Z).E
      (Fin.castAdd (Zonotope.ofIndep Z).p k) (Fin.castAdd (Zonotope.ofIndep Z).h l)
      = P.E k l := fun k l => by
    unfold Real.PolyZonotope.plusE
    rw [Fin.append_left (u := fun k => Fin.append (P.E k) fun _ => (0 : ℕ)), Fin.append_left]
  funext k l
  exact key k l

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
