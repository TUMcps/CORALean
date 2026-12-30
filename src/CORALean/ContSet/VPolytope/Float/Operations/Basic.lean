module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Rat
public import CORALean.ContSet.Interval.Float.Operations.BoundNegProj
public import CORALean.ContSet.Interval.Float.Operations.BoundProj
public import CORALean.ContSet.VPolytope.Float.Operations.NominalBoundNegProj
public import CORALean.ContSet.VPolytope.Float.Operations.NominalBoundProj
public import CORALean.ContSet.VPolytope.Float.VPolytope

@[expose] public section

/-!
# `ContSet/VPolytope/Float/Operations`: small declarations

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --


namespace CORALean.Float

section

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ===================================  `VPolytope.bordered`  =================================== --
-- Authors:       Claude Opus 5.5
-- Written:       04-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- A float vertex matrix `V` (`n × k`) with a row of ones appended: `[V; 1ᵀ]`, `(n + 1) × k`. Its
right inverse reaches, besides the points near the vertices' mean, the weights' sum, which is
what a convex combination fixes at one. -/
def VPolytope.bordered (P : VPolytope (Vec 𝕋 n)) : Mat 𝕋 (n + 1) P.k := fun i j =>
  if h : i.val < n then P.V j ⟨i.val, h⟩ else one

end


section

open FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =================================  `VPolytope.boundNegProj`  ================================= --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   05-September-2026
-- Reviewed:      ---

/-- The nominal bound and the error box's own, added. -/
def VPolytope.boundNegProj (P : VPolytope (Vec 𝕋 n)) (j : Fin n) :
    FloatBound 𝕋 P.toSet (-LinearMap.proj j) :=
  InflatedContSet.boundOfParts (P.nominalBoundNegProj j) (P.I_error.boundNegProj j)


-- ==================================  `VPolytope.boundProj`  =================================== --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   05-September-2026
-- Reviewed:      ---

/-- The nominal bound and the error box's own, added. -/
def VPolytope.boundProj (P : VPolytope (Vec 𝕋 n)) (j : Fin n) :
    FloatBound 𝕋 P.toSet (LinearMap.proj j) :=
  InflatedContSet.boundOfParts (P.nominalBoundProj j) (P.I_error.boundProj j)

end

section

variable {α : Type}


-- =================================  `VPolytope.hasNoVertex`  ================================== --
-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Whether the vertex list is empty, the test for the empty set of vectors or matrices. -/
def VPolytope.hasNoVertex (P : VPolytope α) : Bool :=
  P.k == 0


end

section

variable {n : ℕ}


-- ===============================  `VPolytope.weightedVertices`  =============================== --
-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The weighted sum of the vertices; a missing weight counts as zero. -/
def VPolytope.weightedVertices (V : List (Fin n → ℚ)) (β : List ℚ) : Fin n → ℚ :=
  fun i => ∑ j : Fin V.length, β.getD j 0 * V[j] i


-- ==================================  `VPolytope.weightSum`  =================================== --
-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The sum of the weights, one per vertex; a missing weight counts as zero. -/
def VPolytope.weightSum (V : List (Fin n → ℚ)) (β : List ℚ) : ℚ :=
  ∑ j : Fin V.length, β.getD j 0


end

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
