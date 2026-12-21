module

public import CORALean.Global.Tensor

@[expose] public section

/-!
# A linear program as CORA.cpp's dense solver takes it

The program `min fᵀx` over `Aineq x ≤ bineq`, `Aeq x = beq`, `lb ≤ x ≤ ub` in `n` variables, as
CORA.cpp's `LinProg` (`linprog.h`) holds it: the matrices row-major, an empty `Aineq` or `Aeq`
meaning no such rows and an empty `lb` or `ub` meaning no such bound. A bound may be infinite.
`LinProgResult` is what the solver returns for one cost: how it ended, and at an optimum the
minimizer, the value and the multipliers of the inequality and equality rows. `LinProgTableau` is
the solver's state after phase 1, which every cost starts from. `LinProgCertificate` is what is
proved of one cost from the solver's answer.
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   21-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- The program `min fᵀx` over `Aineq x ≤ bineq`, `Aeq x = beq` and `lb ≤ x ≤ ub`. -/
structure LinProg (𝕋 : Type) where
  /-- The number of variables. -/
  n : ℕ
  /-- The cost, `n` entries or none. -/
  f : Array 𝕋
  /-- The inequality rows, row-major with `n` columns. -/
  Aineq : Array 𝕋
  /-- The right-hand sides of the inequality rows. -/
  bineq : Array 𝕋
  /-- The equality rows, row-major with `n` columns. -/
  Aeq : Array 𝕋
  /-- The right-hand sides of the equality rows. -/
  beq : Array 𝕋
  /-- The lower bounds, `n` entries or none. -/
  lb : Array 𝕋
  /-- The upper bounds, `n` entries or none. -/
  ub : Array 𝕋

/-- How the solver ended. -/
inductive LinProgStatus where
  /-- An optimal solution was found. -/
  | optimal
  /-- The program has no feasible point. -/
  | infeasible
  /-- The program is unbounded. -/
  | unbounded
  deriving DecidableEq, Repr

/-- What the solver returns for one cost; the values are set at an optimum only. -/
structure LinProgResult (𝕋 : Type) where
  /-- How the solver ended. -/
  status : LinProgStatus
  /-- The minimizer. -/
  x : Array 𝕋
  /-- The optimal value. -/
  fval : 𝕋
  /-- The multipliers of the inequality rows. -/
  dualIneq : Array 𝕋
  /-- The multipliers of the equality rows. -/
  dualEq : Array 𝕋

/-- What is proved of one cost from the solver's answer (`LinProg.certify`): each field is either
absent or carries a theorem (`LinProg.IsCertificate`). -/
structure LinProgCertificate (𝕋 : Type) where
  /-- A lower bound on the cost over the feasible set. -/
  lower : Option 𝕋
  /-- An upper bound on the cost of a feasible point. -/
  upper : Option 𝕋
  /-- A feasible point. -/
  point : Option (Array 𝕋)
  /-- Whether the feasible set is proved empty. -/
  empty : Bool

/-- The program after phase 1, which does not depend on the cost: the standard form
`M y = r, y ≥ 0` in a tableau of `m` rows of width `W` (the `N` columns of the standard form, the
artificial ones, the right-hand side). -/
structure LinProgTableau (𝕋 : Type) where
  /-- How each original variable is written with nonnegative ones:
  `x = offset + s₁ y[c₁] + s₂ y[c₂]`, as `(offset, (c₁, s₁), (c₂, s₂))`. -/
  map : Array (𝕋 × Option (ℕ × 𝕋) × Option (ℕ × 𝕋))
  /-- The number of rows. -/
  m : ℕ
  /-- The number of columns of the standard form. -/
  N : ℕ
  /-- The width of a row of the tableau. -/
  W : ℕ
  /-- The tableau, row-major. -/
  T : Array 𝕋
  /-- The basic column of each row. -/
  basis : Array ℕ
  /-- The unit column each row started with, where `B⁻¹` sits. -/
  start : Array ℕ
  /-- Whether a row was multiplied by `-1` (its right-hand side was negative). -/
  flipped : Array Bool
  /-- Whether phase 1 found a feasible point. -/
  feasible : Bool

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
