module

public import CORALean.Global.LinProg.LinearProgram

@[expose] public section

/-!
# A polytope in halfspace form on the host

The rows CORA.cpp's linear programs over a polytope read (`HostH`): `n` coordinates, the
inequality rows `A x ≤ b` and the equality rows `Ae x = be`. `HalfspaceSupport` is the optimum of
a linear function over them, `BoxMaximum` the largest value over the rows cut by a box.
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {𝕋 : Type}


-- ========================================  MAIN TYPE  ========================================= --

/-- A polytope in halfspace form on the host: `n` coordinates, the inequality rows `A x ≤ b` and the
equality rows `Ae x = be`. -/
structure HalfspaceRows (𝕋 : Type) where
  /-- The number of coordinates. -/
  n : ℕ
  /-- The inequality rows. -/
  A : Array (Array 𝕋)
  /-- Their right-hand sides. -/
  b : Array 𝕋
  /-- The equality rows. -/
  Ae : Array (Array 𝕋)
  /-- Their right-hand sides. -/
  be : Array 𝕋

/-- The optimum of a linear function over a polytope: how the program ended, the value (`±∞` if
unbounded or empty) and a point. -/
structure HalfspaceSupport (𝕋 : Type) where
  /-- How the program ended. -/
  status : LinProgStatus
  /-- The value. -/
  value : 𝕋
  /-- The point. -/
  x : Array 𝕋

/-- The largest value of a cost over the programs of a box and the point that takes it. -/
structure BoxMaximum (𝕋 : Type) where
  /-- The largest value. -/
  value : 𝕋
  /-- The point. -/
  x : Array 𝕋

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
