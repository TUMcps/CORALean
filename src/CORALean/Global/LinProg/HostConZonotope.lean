module

@[expose] public section

/-!
# A constrained zonotope on the host

The values of a single constrained zonotope as CORA.cpp's linear programs read them
(`HostConZonotope`): `n` dimensions, `m` factors, the center, the generators and the constraints
`A x = b` on the factors.
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {𝕋 : Type}


-- ========================================  MAIN TYPE  ========================================= --

/-- A constrained zonotope on the host: `n` dimensions, `m` factors, the center `c`, the
generators `G` (`n` rows of `m`) and the constraints `A x = b` on the factors (rows of `m`). -/
structure HostConZonotope (𝕋 : Type) where
  /-- The dimension. -/
  n : Nat
  /-- The number of factors. -/
  m : Nat
  /-- The center. -/
  c : Array 𝕋
  /-- The generators, row by row. -/
  G : Array (Array 𝕋)
  /-- The constraint rows on the factors. -/
  A : Array (Array 𝕋)
  /-- Their right-hand sides. -/
  b : Array 𝕋

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
