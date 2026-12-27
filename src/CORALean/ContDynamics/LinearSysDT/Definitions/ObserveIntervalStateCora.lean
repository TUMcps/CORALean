module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# State of CORA.cpp's interval observer

What `priv_observe_interval` carries through its loop, [1, Alg. 1]: the point estimate `x̂`, the
error `E₀` of the initial set through `M^k`, the error `D` of the next step, and the sums `c` and
`r` of the centers and of the radii of the errors of the steps so far. CORA carries one box for the
two sums (`LinearSysDT.ObserveIntervalState`).

## References

* [1] [M. Althoff. "Guaranteed State Estimation in CORA 2021". 8th International Workshop on Applied
      Verification of Continuous and Hybrid Systems (ARCH21),
      2021.](../../../../../references/2021/althoff-arch-state-estimation.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The state of the observer: the point `x`, the errors `E₀` of `X₀` and `D` of the next step, and
the sums `c` (between two roundings) of the centers and `r` of the radii of the errors so far. -/
structure LinearSysDT.ObserveIntervalStateCora (𝕋 : Type) (n : ℕ) where
  x : Vec 𝕋 n
  E₀ : Zonotope (Vec 𝕋 n)
  D : Zonotope (Vec 𝕋 n)
  c : Interval (Vec 𝕋 n)
  r : Vec 𝕋 n

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
