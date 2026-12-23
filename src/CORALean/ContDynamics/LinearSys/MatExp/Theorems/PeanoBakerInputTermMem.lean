module

public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.PeanoBakerMemFamily
public import CORALean.ContSet.Interval.Real.Theorems.MatPowOuter
public import CORALean.ContSet.Interval.Real.Theorems.MemPoint

@[expose] public section

/-!
# The `k`-th Peano–Baker term of an input, inside the `k`-th box power of its set

When every `A(σ)` lies in `B` and every `u(σ)` in `U`, `V_k(s)` lies in `s^{k+1}/(k+1)!` times the
closed convex hull of `matPow B k` applied to `U`: the powers of the box are a family that every
`A(σ)` maps along (`MatExp.peanoBaker_mem_family`). The hull is the point: `{N v}` for `N` in a box
and `v ∈ U` is not convex, and an average of such products need not be one.

## Inputs
* `B` – interval matrix
* `A` – time-varying matrix
* `u` – input signal
* `U` – input set
* `t` – time
* `k` – term index

## Hypotheses
* `hA` – matrix entries integrable
* `hAB` – matrix stays in the box
* `hu` – input integrable
* `ht` – time nonnegative
* `huU` – input values lie in the set

## Conclusion
* the input term lies in the scaled closed convex hull of the box power applied to the set
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       02-October-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Matrix MeasureTheory Pointwise

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- `V_k(s)` is `s^{k+1}/(k+1)!` times a point of the closed convex hull of the
`k`-th box power applied to the input set. -/
theorem MatExp.peanoBakerInputTerm_mem {B : Interval (Mat ℝ n n)} {A : ℝ → Mat ℝ n n}
    (hA : ∀ i j a b, IntervalIntegrable (fun s => A s i j) volume a b)
    (hAB : ∀ s, A s ∈ B.toSet) {u : ℝ → Vec ℝ n}
    (hu : ∀ a b, IntervalIntegrable u volume a b) {U : Set (Vec ℝ n)} {t : ℝ} (ht : 0 ≤ t)
    (huU : ∀ s ∈ Set.Icc 0 t, u s ∈ U) (k : ℕ) :
    ∀ s ∈ Set.Icc 0 t, MatExp.peanoBakerInputTerm A u k s
      ∈ (s ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) • closure (convexHull ℝ
        {z | ∃ N ∈ (Interval.matPow B k).toSet, ∃ v ∈ U, z = N *ᵥ v}) :=
  (MatExp.peanoBaker_mem_family hA (𝒞 := fun k => (Interval.matPow B k).toSet)
    (Interval.mem_point 1) fun k s _ hN => Interval.matMul_outer B (B.matPow k) (hAB s) hN).2
    hu ht huU k

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
