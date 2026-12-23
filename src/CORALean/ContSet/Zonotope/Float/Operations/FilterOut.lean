module

public import CORALean.ContSet.Zonotope.Float.Operations.ContainsZonotope
public import CORALean.ContSet.Zonotope.Float.Operations.Isequal
public import CORALean.ContSet.Zonotope.Float.Operations.RightInvCandidate

@[expose] public section

/-!
# `Zonotope.filterOut`, over a floating-point scalar

CORA's `@zonotope/filterOut(Z)` [1]: from a list of parallelotopes, delete those "covered by other
parallelotopes", whose union may be needed. Certified here is the easiest cover: the cell lies in
*one* other cell, by `Zonotope.containsZonotope` (`rightInvCandidate` the proposed right inverse),
or is equal to one (`Zonotope.isequal`), which that certificate refuses for want of slack.

CORA's rule deletes both of two equal cells (`Real.Zonotope.filterOut_pair`). Here the cells are
taken from the last to the first, and one goes only if a cell that is still there contains it, so
the union is kept (`Zonotope.filterOut_union`). CORA's sort by volume is not modelled.

## Inputs
* `Zs` – cells

## Output
* the cells that stay

## References

* [1] `contSet/@zonotope/filterOut.m`, CORA (Sep. 2025), by M. Althoff (2008). No paper behind the
      rule was confirmed.
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       10-October-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The cells that go, given those of `inds` from the last on: a cell joins them if one that is not
among them is certified to contain it. -/
@[step_of Zonotope.filterOut]
def Zonotope.step_filterOutRemoved (covered : Fin m → Fin m → Bool) (inds : List (Fin m)) :
    List (Fin m) :=
  inds.foldr (fun ind removed =>
    if (List.finRange m).any fun j => j ≠ ind && !removed.contains j && covered ind j
    then ind :: removed else removed) []


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The cells that stay: every other one lies in one of them. -/
def Zonotope.filterOut (Zs : Fin m → Zonotope (Vec 𝕋 n)) : Finset (Fin m) :=
  let covered := fun (ind j : Fin m) =>                              -- P_ind \ P_j has no remainder
    (Zs ind).isequal (Zs j) || (Zs j).containsZonotope (Zs ind)
      (Zonotope.rightInvCandidate fun i k => (Zs j).G k i)
  let removed := Zonotope.step_filterOutRemoved covered (List.finRange m)
  Finset.univ.filter fun ind => !removed.contains ind

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
