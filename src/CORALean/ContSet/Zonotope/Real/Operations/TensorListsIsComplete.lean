module

public import CORALean.ContSet.Zonotope.Real.Operations.TensorLists
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Multiset.Basic

@[expose] public section

/-!
# The lists of a tensor product cover every triple once

What `tensorMultiplication` needs of CORA's `options.list`: `perm` runs over every ordered triple
of generators exactly once, and rows of one column of the result hold the same generators in
another order. Without a triple the result misses its term.

## Inputs
* `k` – number of generators
* `L` – permutation lists

## Output
* whether the lists are complete
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every triple in one row, and the rows of a column reorderings of one another. -/
def Zonotope.TensorLists.isComplete {k : ℕ} (L : Zonotope.TensorLists k) : Bool :=
  let ks := List.finRange k
  let ps := List.finRange L.P
  -- every triple occurs, and there are no more rows than triples
  L.P == k * (k * k) && (ks.all fun a => ks.all fun b => ks.all fun c =>
      ps.any fun p => L.perm p 0 == a && L.perm p 1 == b && L.perm p 2 == c) &&
    -- rows of one column hold the same indices
    ps.all fun p => ps.all fun q => L.map p != L.map q ||
      ({L.perm p 0, L.perm p 1, L.perm p 2} : Multiset (Fin k)) ==
        {L.perm q 0, L.perm q 1, L.perm q 2}

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
