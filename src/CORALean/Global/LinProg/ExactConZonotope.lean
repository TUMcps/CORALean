module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# A constrained zonotope with rational data

The points `c + G x` of the factors `x` in `[-1, 1]ᵐ` with `A x = b`, all data rational: what a
certificate about a constrained zonotope is checked against. Stored values are such data exactly
(`HostConZonotope.exact`); so is a difference of two stored centers, which a stored one would round.
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- A constrained zonotope over ℚ: `n` dimensions and `m` factors, the generators `G` and the
constraint rows `A` row by row, a missing entry `0`. -/
structure ExactConZonotope where
  /-- The dimension. -/
  n : ℕ
  /-- The number of factors. -/
  m : ℕ
  /-- The center. -/
  c : Array ℚ
  /-- The generators, a row per dimension. -/
  G : Array (Array ℚ)
  /-- The constraint rows on the factors. -/
  A : Array (Array ℚ)
  /-- Their right-hand sides. -/
  b : Array ℚ

namespace ExactConZonotope

/-- The entry `(i, j)` of rows, `0` where missing. -/
def entry (M : Array (Array ℚ)) (i j : ℕ) : ℚ := (M.getD i #[]).getD j 0

/-- Factors of the set: in the unit box and on every constraint. -/
def IsFactor (S : ExactConZonotope) (x : Fin S.m → ℝ) : Prop :=
  (∀ j, |x j| ≤ 1) ∧ ∀ k < S.b.size, ∑ j : Fin S.m, (entry S.A k j : ℝ) * x j = (S.b.getD k 0 : ℚ)

/-- The point `c + G x`. -/
def point (S : ExactConZonotope) (x : Fin S.m → ℝ) : Fin S.n → ℝ :=
  fun i => (S.c.getD i 0 : ℚ) + ∑ j : Fin S.m, (entry S.G i j : ℝ) * x j

/-- The points of the set. -/
def toSet (S : ExactConZonotope) : Set (Fin S.n → ℝ) := S.point '' {x | S.IsFactor x}

end ExactConZonotope

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
