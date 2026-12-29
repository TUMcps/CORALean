module

public import CORALean.ContDynamics.LinearSys.Operations.BackReachRowsFloat

@[expose] public section

/-!
# The outer backward set at the end time, in floats

The states that no input keeps out of the target `C x ≤ d` after `N` steps, [1, Def. 6], from
outside: the rows of `backReachRowsFloat`, whose box `Y` turns the error of the normals into one of
the offsets.

## Inputs
* `A` – system matrix
* `M` – computed exponential of a step
* `T` – computed integral of the exponential over a step
* `Δt` – step size
* `N` – number of steps
* `C` – normals of the target
* `d` – offsets of the target
* `B` – input matrix
* `cu` – center of the input set
* `Gu` – generators of the input set, as columns
* `E` – disturbance matrix
* `cw` – center of the disturbance set
* `Gw` – generators of the disturbance set, as columns
* `z` – a point of the result
* `Y` – box of the result

## Output
* the halfspaces of the set, or none

## References

* [1] [M. Wetzlinger and M. Althoff. "Backward Reachability Analysis of Perturbed Continuous-Time
      Linear Systems Using Set Propagation". IEEE Transactions on Automatic Control,
      2026.](../../../../../references/2026/wetzlinger-tac-backward-reachability.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m p r q k : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The normals and the offsets, or `none` without the rows, or if `z` is not certified to be a
point of the set. -/
def LinearSys.backReachPointFloat (A M T : Mat 𝕋 n n) (Δt : 𝕋) (N : ℕ) (C : Mat 𝕋 k n)
    (d : Vec 𝕋 k) (B : Mat 𝕋 n m) (cu : Vec 𝕋 m) (Gu : Mat 𝕋 m p) (E : Mat 𝕋 n r) (cw : Vec 𝕋 r)
    (Gw : Mat 𝕋 r q) (z : Vec 𝕋 n) (Y : Interval (Vec 𝕋 n)) :
    Option (Mat 𝕋 k n × Vec 𝕋 k) := do
  -- 1. the rows after the steps
  let s ← LinearSys.backReachRowsFloat A M T Δt N C d B cu Gu E cw Gw
  -- 2. the point, and the error of the normals over three times the box
  let ρ := maximum zero (maximumOver fun j => maximum (absolute (Y.inf j)) (absolute (Y.sup j)))
  guard (ltStrict zero ρ = true)
  guard (∀ i, le (sumUp fun j => mulUp (s.normal i j) (z j)) (s.offset i) = true)
  pure (s.normal, fun i => addUp (s.offset i) (mulUp (s.spread i) (addUp (addUp ρ ρ) ρ)))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
