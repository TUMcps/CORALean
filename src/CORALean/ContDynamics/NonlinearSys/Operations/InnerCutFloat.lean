module

public import CORALean.ContDynamics.LinearSys.Operations.SampledDistanceFloat
public import CORALean.ContDynamics.NonlinearSys.Definitions.InnerCut
public import CORALean.ContSet.Interval.Float.Operations.Center
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat

@[expose] public section

/-!
# The Minkowski difference of a step of the inner reach, in floats

[1, Alg. 1], line 15: the start polytope `C x ≤ d` mapped by `x ↦ M (x - xs) + c`, less the error of
the step. `M` is a computed `e^{AΔt}`, `K` a computed inverse of it; any two matrices would be
sound. The error is the box `Z` of what a run adds to `e^{AΔt}(x - xs)` and the distance of `M` to
the exact exponential (`sampledDistanceFloat`) over the box `X` of the start polytope. The normals
are a rounded `N = C K`, whose polytope `N y ≤ offset₀` has the box `Y`: there the offsets still
shrink by what `N M` differs from `C`. The two boxes are certified by linear programs.

## Inputs
* `A` – matrix of the linearization
* `M` – computed exponential
* `K` – computed inverse of the exponential
* `Δt` – step size
* `C` – normals of the start polytope
* `d` – offsets of the start polytope
* `X` – box of the start polytope
* `xs` – expansion point
* `Z` – box of the error
* `Y` – box of the polytope before the last correction

## Output
* the polytope at the end of the step, or none

## References

* [1] [M. Wetzlinger, A. Kulmburg and M. Althoff. "Inner Approximations of Reachable Sets for
      Nonlinear Systems using the Minkowski Difference". IEEE Control Systems Letters,
      2024.](../../../../../references/2024/wetzlinger-lcss-inner-minkowski-difference.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- A bound of `|x - c|` for `x` between `lo` and `hi`. -/
@[step_of NonlinearSys.innerCutFloat]
def NonlinearSys.step_cutReach (lo hi c : 𝕋) : 𝕋 :=
  maximum (absolute (subUp hi c)) (absolute (subUp c lo))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The polytope `N y ≤ offset`, or `none` if `M` has no distance or `K M` is far from `1`. -/
def NonlinearSys.innerCutFloat (A M K : Mat 𝕋 n n) (Δt : 𝕋) (C : Mat 𝕋 k n) (d : Vec 𝕋 k)
    (X : Interval (Vec 𝕋 n)) (xs : Vec 𝕋 n) (Z Y : Interval (Vec 𝕋 n)) :
    Option (NonlinearSys.InnerCut 𝕋 k n) := do
  -- 1. the error: the box of the step and the rounding of the exponential over the start set
  let c := (Interval.point Z.center).materialise.inf
  let δ ← LinearSys.sampledDistanceFloat (q := 0) A (fun _ j => j.elim0) Δt M
  let s := sumUp fun j => NonlinearSys.step_cutReach (X.inf j) (X.sup j) (xs j)
  let r := (Interval.point fun j =>
    addUp (NonlinearSys.step_cutReach (Z.inf j) (Z.sup j) (c j)) (mulUp δ s)).materialise.inf
  -- 2. the normals `C K`, and the offsets less the error
  let CK := (Interval.matMul (Interval.point C) (Interval.point K)).materialiseMat
  let N := CK.inf
  let o₀ := (Interval.point fun i => subDown
    (addDown (subDown (d i) (sumUp fun j => mulUp (C i j) (xs j))) (sumDown fun j =>
      mulDown (N i j) (c j))) (sumUp fun j => mulUp (absolute (N i j)) (r j))).materialise.inf
  -- 3. how far `K M` is from the identity
  let KM := (Interval.matMul (Interval.point K) (Interval.point M)).materialiseMat
  let κ := maximum zero (maximumOver fun i => sumUp fun j =>
    NonlinearSys.step_cutReach (KM.inf i j) (KM.sup i j) (if i = j then one else zero))
  guard (le κ (half one) = true)
  -- 4. the preimages lie within `ω` of `xs`, and the offsets shrink by what `N M` misses
  let q := (Interval.point fun j =>
    addUp (NonlinearSys.step_cutReach (Y.inf j) (Y.sup j) (c j)) (r j)).materialise.inf
  let w := maximum zero (maximumOver fun i => sumUp fun j => mulUp (absolute (K i j)) (q j))
  let ω := addUp w w
  let o := fun i => subDown (o₀ i) (addUp
    (sumUp fun j => mulUp (NonlinearSys.step_cutReach (CK.inf i j) (CK.sup i j) (N i j)) (q j))
    (mulUp (mulUp (sumUp fun j => absolute (C i j)) κ) ω))
  pure ⟨N, o₀, o, c, r⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
