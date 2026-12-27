module

public import Mathlib.Data.Nat.Notation

@[expose] public section

/-!
# What the search of the zonotope verification finds after a pass

`VerifyDistances` are CORA's four distances of a pass: how far the outer and the inner
approximations reach out of the safe sets (`go`, `gi`, the largest over the steps), and into (`fo`,
the largest) or from (`fi`, the smallest) the unsafe sets, each with the step that has it.
`VerifyChoice` is what follows: a witness is sought, the error bound is refined, or the search ends.
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- The distances of a pass with their steps, none where no step has one. -/
structure LinearSys.VerifyDistances (𝕋 : Type) where
  /-- The outer approximations out of the safe sets. -/
  go : 𝕋
  /-- The inner approximations out of the safe sets. -/
  gi : 𝕋
  /-- The outer approximations into the unsafe sets. -/
  fo : 𝕋
  /-- The inner approximations from the unsafe sets. -/
  fi : 𝕋
  /-- The step of `go`. -/
  stepGo : Option ℕ
  /-- The step of `gi`. -/
  stepGi : Option ℕ
  /-- The step of `fo`. -/
  stepFo : Option ℕ
  /-- The step of `fi`. -/
  stepFi : Option ℕ
  /-- The specification of `fi`. -/
  specFi : ℕ

/-- What the search does after a pass. -/
inductive LinearSys.VerifyChoice (𝕋 : Type) where
  /-- A witness against `spec` is sought in `step`, then in `furthest`; else it is undecided. -/
  | witness (spec step : ℕ) (furthest : Option ℕ)
  /-- The next pass has the error bound `error`. -/
  | next (error : 𝕋)
  /-- The refinements by a factor are spent. -/
  | spent
  /-- There is no positive next error bound. -/
  | failed

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
