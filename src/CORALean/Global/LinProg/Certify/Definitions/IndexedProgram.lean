module

public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# A linear program over named variables

A program whose variables are the elements of a type `ι`, in the order `order` in which a solver
holds them: a sum type for blocks of variables, a product for copies of a block. Its rows are read
off block by block, and so is what they mean over ℝ (`Feasible`, `value`), without the arithmetic of
flat indices. A bound that is `none` is no bound.
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic


-- ========================================  MAIN TYPE  ========================================= --

/-- `min cost'y` over `a'y ≤ b` for the rows `ineq`, `a'y = b` for the rows `eq` and
`lower ≤ y ≤ upper`. -/
structure IndexedProgram (𝕋 ι : Type) where
  /-- The number of variables. -/
  n : ℕ
  /-- The order in which a solver holds the variables. -/
  order : Fin n ≃ ι
  /-- The cost. -/
  cost : ι → 𝕋
  /-- The inequality rows with their right-hand sides. -/
  ineq : List ((ι → 𝕋) × 𝕋)
  /-- The equality rows with their right-hand sides. -/
  eq : List ((ι → 𝕋) × 𝕋)
  /-- The lower bounds. -/
  lower : ι → Option 𝕋
  /-- The upper bounds. -/
  upper : ι → Option 𝕋

namespace IndexedProgram

variable {𝕋 ι : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [Fintype ι]

/-- The real points that satisfy every row and every bound. -/
def Feasible (P : IndexedProgram 𝕋 ι) : Set (ι → ℝ) :=
  {y | (∀ r ∈ P.ineq, ∑ i, toReal (r.1 i) * y i ≤ toReal r.2) ∧
    (∀ r ∈ P.eq, ∑ i, toReal (r.1 i) * y i = toReal r.2) ∧
    ∀ i, (∀ l, P.lower i = some l → toReal l ≤ y i) ∧ ∀ u, P.upper i = some u → y i ≤ toReal u}

/-- The real value of the cost at `y`. -/
noncomputable def value (P : IndexedProgram 𝕋 ι) (y : ι → ℝ) : ℝ := ∑ i, toReal (P.cost i) * y i

end IndexedProgram

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
