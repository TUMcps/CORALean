module

public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# A specification as the search of the zonotope verification reads it

The halfspaces `a'y ≤ b` of one safe or unsafe set, their normals scaled to unit length so that
`a'y - b` is a distance (`LinearSys.verifyPolytopesFloat`). `axis` marks one halfspace perpendicular
to an axis, where the outer approximation alone shows a violation.
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The halfspaces `(a, b)` of one safe or unsafe set in `q` outputs. -/
structure LinearSys.VerifyPolytope (𝕋 : Type) (q : ℕ) where
  /-- The halfspaces, their normals of unit length. -/
  rows : List (Vec 𝕋 q × 𝕋)
  /-- The number of the specification. -/
  spec : ℕ
  /-- Whether it is one halfspace perpendicular to an axis. -/
  axis : Bool

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q : ℕ}

open SoundFloatArithmetic

/-- The outputs in every halfspace. -/
def LinearSys.VerifyPolytope.toSet (P : LinearSys.VerifyPolytope 𝕋 q) : Set (Vec ℝ q) :=
  {y | ∀ ab ∈ P.rows, ∑ i, toReal (ab.1 i) * y i ≤ toReal ab.2}

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
