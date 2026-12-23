module

public import CORALean.Global.LinProg.LinearProgram
public import CORALean.Global.Float.Interfaces
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# `Global/LinProg/Certify/Definitions`: small declarations

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --


namespace CORALean

namespace LinProg

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ======================================  `affineValue`  ======================================= --
-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `dᵀ(c + Gx)`, a row of `G` per entry of `c`, the entries read as reals, a missing one `zero`. -/
noncomputable def affineValue (lp : LinProg 𝕋) (G : Array (Array 𝕋)) (c d : Array 𝕋)
    (x : Fin lp.n → ℝ) : ℝ :=
  ∑ i : Fin c.size, toReal (d.getD i zero) *
    (toReal (c.getD i zero) + ∑ j : Fin lp.n, toReal ((G.getD i #[]).getD j zero) * x j)


-- =========================================  `costOf`  ========================================= --
-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The real value `Σⱼ cⱼ xⱼ` of the cost `c` at `x`, an entry missing from `c` read as `zero`. -/
noncomputable def costOf {n : ℕ} (c : Array 𝕋) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, toReal (c.getD j zero) * x j


-- =======================================  `hullPoint`  ======================================== --
-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The real point of the first `n` entries of a row, a missing one read as `zero`. -/
noncomputable def hullPoint (n : ℕ) (v : Array 𝕋) : Fin n → ℝ := fun i => toReal (v.getD i zero)

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
