module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifyZonoGenSet

@[expose] public section

/-!
# The points of a list of generators whose first coefficients are given

`{Σⱼ βⱼ gⱼ | |βⱼ| ≤ 1}` with `βⱼ = bⱼ` for the first generators, as many as `b` has: the generators
of the initial set keep their coefficients through a run, so a set over a step is read at them.

## Inputs
* `b` – coefficients of the first generators
* `G` – generators

## Output
* the points with these coefficients; none if there are fewer generators
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {q : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `{Σⱼ βⱼ gⱼ | |βⱼ| ≤ 1, βⱼ = bⱼ for the first}` for the generators `G`. -/
def LinearSys.verifyZonoGenAt (b : List ℝ) (G : List (Vec ℝ q)) : Set (Vec ℝ q) :=
  match b, G with
  | [], G => LinearSys.verifyZonoGenSet G
  | _ :: _, [] => ∅
  | β :: b, g :: G => {x | ∃ y ∈ LinearSys.verifyZonoGenAt b G, x = β • g + y}

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
