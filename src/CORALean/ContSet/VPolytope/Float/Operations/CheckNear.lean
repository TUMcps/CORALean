module

public import CORALean.ContSet.VPolytope.Float.Operations.CheckWeights

@[expose] public section

/-!
# Whether every point of a union of polytopes is within a distance of another union

For every piece of `P` the witness names one piece of `Q` and, per vertex, weights whose point
of that piece lies within the Euclidean distance `d` of the vertex.

## Inputs
* `d` – distance
* `P` – the union whose points are near
* `Q` – the other union
* `wit` – per piece of `P`, the index into `Q` and the weights per vertex

## Output
* whether every vertex is near
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def VPolytope.checkNear (d : ℚ) (P Q : List (List (Fin n → ℚ)))
    (wit : List (ℕ × List (List ℚ))) : Bool :=
  (0 ≤ d && ∀ r : Fin P.length, ∀ a : Fin P[r].length,
    let V := Q.getD (wit.getD r (0, [])).1 []
    let β := (wit.getD r (0, [])).2.getD a []
    (∀ b ∈ β, 0 ≤ b) ∧ 0 < VPolytope.weightSum V β ∧
      ∑ i, (VPolytope.weightedVertices V β i - VPolytope.weightSum V β * P[r][a] i) ^ 2 ≤
        (d * VPolytope.weightSum V β) ^ 2 : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
