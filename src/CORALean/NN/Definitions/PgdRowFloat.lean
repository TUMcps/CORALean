module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# A sample row of the float attack of verify

One row of CORA.cpp's `PgdAttack::Rows` (`priv_verify_attacks.cpp`): the interval `[lo, hi]` of
the sample, its radius `(hi - lo) · 0.5` and center `(lo + hi) · 0.5`, its case, whether it is
the first sample of its interval, the polytope it aims at with `pgd_targeted`, and the fraction of
the radius its sign steps take.
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- One sample row of the attack on inputs of `n`. -/
structure SetBasedNet.PgdRow (𝕋 : Type) (n : ℕ) where
  lo : Vector 𝕋 n
  hi : Vector 𝕋 n
  radius : Vector 𝕋 n
  center : Vector 𝕋 n
  /-- The case of the interval (its index). -/
  case : ℕ
  /-- The first sample of its interval: at the center in the first round. -/
  first : Bool
  /-- The polytope of `pgd_targeted`, `0` without. -/
  target : ℕ
  /-- The fraction of the radius of a sign step. -/
  fraction : 𝕋

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
