module

public import CORALean.ContDynamics.LinParamSys.Operations.TimeIntervalOneParamFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.MatZonoCorrectionMatrixFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.PowMemOneParamPowerBoxesFloat

@[expose] public section

/-!
# The first step at one uncertain parameter holds the flow of every member at every time

`e^{As} x` splits into a point of the segment from `x` to `e^{AΔt} x`, which `linComb` holds, and
the interpolation error, which `F` holds as the powers of `A` lie in the boxes of
`MatExp.oneParamPowerBoxes` [1, Thm. 1].

## Inputs
* `Z` – matrix zonotope of the system
* `E` – matrix zonotope of the exponential
* `Δt` – step size
* `m` – Taylor order minus two
* `R` – initial zonotope
* `A` – member of the system's matrix zonotope
* `x` – start point
* `s` – time

## Hypotheses
* `h` – one generator
* `hΔt` – step positive
* `hεF` – correction order admissible
* `hA` – `A` lies in the matrix zonotope
* `hE` – the member's exponential over the step lies in `E`
* `hx` – `x` lies in `R`
* `hs0` – time nonnegative
* `hs` – time at most the step

## Conclusion
* the member's flow of the point lies in the zonotope

## References

* [1] [M. Althoff and J. M. Dolan. "Reachability Computation of Low-Order Models for the Safety
      Verification of High-Order Road Vehicle Models". 2012 American Control Conference (ACC),
      2012.](../../../../../references/2012/althoff-acc-low-order-models.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic NormedSpace Matrix ContSet ContSetLike

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.timeIntervalOneParamFloat_outer
    (Z : Zonotope (Mat 𝕋 n n)) (h : Z.h = 1) {E : Zonotope (Mat 𝕋 n n)} {Δt : 𝕋} {m : ℕ}
    (hΔt : 0 < toReal Δt)
    (hεF : toReal (MatExp.normUpperBound (Interval.smul Δt Δt Z.matInterval))
      / (((m + 2 : ℕ) : ℝ) + 2) ≤ 1 / 2)
    (R : Zonotope (Vec 𝕋 n)) {A : Mat ℝ n n} (hA : A ∈ Z.toSet)
    (hE : exp (toReal Δt • A) ∈ E.toSet) {x : Vec ℝ n}
    (hx : x ∈ R.toSet) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ toReal Δt) : -- --- CONCL ---
    exp (s • A) *ᵥ x
      ∈ (LinParamSys.timeIntervalOneParamFloat Z E Δt (m + 2) R).toSet := by -- --- PROOF ---
  set r := toReal Δt
  have hl0 : 0 ≤ s / r := div_nonneg hs0 hΔt.le
  have hl1 : s / r ≤ 1 := (div_le_one hΔt).mpr hs
  -- the flow splits into a point of the segment and the interpolation error
  have hdecomp : exp (s • A) *ᵥ x
      = ((1 - s / r) • x + (s / r) • (exp (r • A) *ᵥ x))
        + (exp (s • A) - 1 - (s / r) • (exp (r • A) - 1)) *ᵥ x := by
    simp only [Matrix.sub_mulVec, smul_mulVec, Matrix.one_mulVec, sub_smul, smul_sub, one_smul]
    abel
  have hEx : exp (r • A) *ᵥ x ∈ toSet (Mtimes.mtimes (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) E R) :=
    Mtimes.mtimes_outer (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) _ R
      (Set.mem_biUnion hE (Set.mem_image_of_mem _ hx))
  -- the interpolation error lies in `F R`
  have hF : (exp (s • A) - 1 - (s / r) • (exp (r • A) - 1)) *ᵥ x ∈ toSet
      (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋])
        (MatExp.matZonoCorrectionMatrix Z (fun i =>
          (MatExp.oneParamPowerBoxes Z (m + 2)).getD i (Interval.point fun _ _ => FloatOps.zero))
          Δt (m + 2)) R) :=
    Mtimes.mtimes_outer (𝕄 := ℐ[𝕋])
      (ContSet := 𝒵[𝕋]) _ R
      (Set.mem_biUnion (MatExp.expDiff_mem_matZonoCorrectionMatrix _ hΔt hεF hA (fun i _ =>
          MatExp.pow_mem_oneParamPowerBoxes Z h (by omega) hA) hs0 hs)
        (Set.mem_image_of_mem _ hx))
  rw [hdecomp]
  refine Plus.plus_outer _ _ (Set.add_mem_add (LinComb.linComb_outer _ _ ?_) hF)
  exact ⟨x, hx, _, hEx, 1 - s / r, ⟨by linarith, by linarith⟩, by rw [sub_sub_cancel]⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
