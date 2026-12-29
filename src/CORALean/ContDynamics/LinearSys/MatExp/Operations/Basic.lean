module

public import Mathlib.Analysis.Matrix.Normed
public import CORALean.Global.Float.FloatOps
public import CORALean.Global.Tensor
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# `ContDynamics/LinearSys/MatExp/Operations`: small declarations

The pairs of generators in the order of CORA's `dependentTerms`, the powers of an interval matrix
from the right, the diagonal similarity `S⁻¹ M S` that a
balanced norm reads a matrix through, and that norm in floats.

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ==================================  `MatExp.orderedPairs`  =================================== --
-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The pairs `i < j`, row by row. -/
def MatExp.orderedPairs (h : ℕ) : List (Fin h × Fin h) :=
  (List.finRange h).flatMap fun i =>
    ((List.finRange h).filter fun j => i.val < j.val).map (Prod.mk i)

end CORALean


namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ================================  `MatExp.powerFromInterval`  ================================ --
-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `P A^j`, multiplied from the right. -/
def MatExp.powerFromInterval (A P : Interval (Mat 𝕋 n n)) : ℕ → Interval (Mat 𝕋 n n)
  | 0 => P
  | j + 1 => (Interval.matMul (MatExp.powerFromInterval A P j) A).materialiseMat

end CORALean.Float


namespace CORALean.Real

open Matrix

variable {n : ℕ}


-- ====================================  `MatExp.scaleConj`  ==================================== --
-- Authors:       Claude Opus 5.5
-- Written:       17-November-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `S⁻¹ M S` for `S = diag s`: the entry `(j, k)` is `M_jk s_k / s_j`. -/
noncomputable def MatExp.scaleConj (s : Fin n → ℝ) (M : Mat ℝ n n) : Mat ℝ n n :=
  diagonal (fun i => (s i)⁻¹) * M * diagonal s

end CORALean.Real


namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ================================  `MatExp.scaledNormUpFloat`  ================================ --
-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `max 0 (maxⱼ Σₖ |m_jk| s_k / s_j)`, every operation rounded up: `≥ ‖S⁻¹ M S‖_∞`. -/
def MatExp.scaledNormUpFloat (s : Vec 𝕋 n) (M : Mat 𝕋 n n) : 𝕋 :=
  maximum zero (maximumOver fun j => sumUp fun k => divUp (mulUp (absolute (M j k)) (s k)) (s j))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
