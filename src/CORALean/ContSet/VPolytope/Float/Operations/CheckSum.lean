module

public import CORALean.ContSet.VPolytope.Float.Operations.CheckWeights

@[expose] public section

/-!
# Whether the sum of two unions of polytopes lies in a third, up to a tolerance

Every unions is a list of convex pieces, each a list of vertices. For every piece `r` of `R` and
`s` of `S` the witness names one piece of `P` and weights that place every sum of a vertex of
`r` and a vertex of `s` in it. With `S` the origin this is `R ⊆ P`.

## Inputs
* `tol` – tolerance per coordinate
* `R` – first union
* `S` – second union
* `P` – the union that holds the sum
* `wit` – per pair of pieces, the index into `P` and the weights per pair of vertices

## Output
* whether every sum is placed
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def VPolytope.checkSum (tol : ℚ) (R S P : List (List (Fin n → ℚ)))
    (wit : List (List (ℕ × List (List (List ℚ))))) : Bool :=
  (∀ r : Fin R.length, ∀ s : Fin S.length, ∀ a : Fin R[r].length, ∀ b : Fin S[s].length,
    VPolytope.checkWeights tol (P.getD ((wit.getD r []).getD s (0, [])).1 []) (R[r][a] + S[s][b])
      ((((wit.getD r []).getD s (0, [])).2.getD a []).getD b []) = true : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
