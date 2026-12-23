module

public import CORALean.ContSet.PolyZonotope.Float.Operations.MtimesIntervalMat
public import CORALean.ContSet.PolyZonotope.Float.Theorems.PlusOfIndepE

@[expose] public section

/-!
# An interval matrix keeps the exponents

`mtimesIntervalMat` maps the generators and adds the radius as independent generators, so its result
is a function of the same factors with the same exponents (`plus_ofIndep_E`). Both sets can then be
combined at one value of the factors (`encloseShared_outer`).

## Inputs
* `IM` – interval matrix
* `P` – polynomial zonotope

## Hypotheses
* none

## Conclusion
* the exponent matrices agree, up to their types
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {m n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- An interval matrix times a polynomial zonotope has its exponents. -/
theorem PolyZonotope.mtimesIntervalMat_E (IM : Interval (Mat 𝕋 m n))
    (P : PolyZonotope (Vec 𝕋 n)) : -- --- CONCL ---
    HEq (PolyZonotope.mtimesIntervalMat IM P).E P.E := by -- --- PROOF ---
  apply heq_of_eq
  funext k l
  show ((PolyZonotope.mtimes (Interval.centerMat IM) P).plus _).materialise.E k l = P.E k l
  have := congrFun (congrFun (PolyZonotope.plus_ofIndep_E
    (PolyZonotope.mtimes (Interval.centerMat IM) P)
    (Interval.mtimesIntervalMat (Interval.matResidual IM.inf IM.sup (Interval.centerMat IM))
      P.zonotope.interval).zonotope) k) l
  refine Eq.trans ?_ this
  simp [PolyZonotope.materialise]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
