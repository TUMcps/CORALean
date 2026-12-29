module

public import CORALean.ContDynamics.LinearSys.Theorems.BackReachRowsFloatSound

@[expose] public section

/-!
# No state is forced into the target if the float rows have no point

If no `y` satisfies the target's normals with the offsets of `backReachRowsFloat`, then the input
can keep every state out of the target `C x ≤ d` at `N Δt`: the set of [1, Def. 6] is empty.

## Inputs
* `sys` – linear system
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
* `s` – the computed rows

## Hypotheses
* `hΔt` – the step size is not negative
* `hs` – `s` are the computed rows
* `hempty` – no point satisfies the normals of the target with their offsets

## Conclusion
* the exact backward set is empty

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

open CORALean.Float FloatOps SoundFloatArithmetic Matrix NormedSpace Set

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m p r q k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.backReachRowsFloat_empty (sys : LinearSys 𝕋 n) {M T : Mat 𝕋 n n}
    {Δt : 𝕋} {N : ℕ} {C : Mat 𝕋 k n} {d : Vec 𝕋 k} {B : Mat 𝕋 n m} {cu : Vec 𝕋 m}
    {Gu : Mat 𝕋 m p} {E : Mat 𝕋 n r} {cw : Vec 𝕋 r} {Gw : Mat 𝕋 r q}
    {s : LinearSys.BackReachRows 𝕋 k n} (hΔt : 0 ≤ toReal Δt)
    (hs : s ∈ LinearSys.backReachRowsFloat sys.A M T Δt N C d B cu Gu E cw Gw)
    (hempty : ∀ y : Vec ℝ n, ¬ ∀ i, (toRealMat C *ᵥ y) i ≤ toReal (s.offset i)) : -- --- CONCL ---
    sys.backReachSetForallExistsExact (S := ExactSet) (Icc 0 (N * toReal Δt))
        ((fun β : Vec ℝ p => toRealMat B *ᵥ (toRealVec cu + toRealMat Gu *ᵥ β)) '' Icc (-1) 1)
        ((fun β : Vec ℝ q => toRealMat E *ᵥ (toRealVec cw + toRealMat Gw *ᵥ β)) '' Icc (-1) 1)
        {x | ∀ i, (toRealMat C *ᵥ x) i ≤ toReal (d i)} (N * toReal Δt) = ∅ := by -- --- PROOF ---
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  exact hempty _ fun i => ((sys.backReachRowsFloat_sound hΔt s hs).2 x hx i).2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
