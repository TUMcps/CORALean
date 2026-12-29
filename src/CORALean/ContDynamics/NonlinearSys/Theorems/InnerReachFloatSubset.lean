module

public import CORALean.ContDynamics.NonlinearSys.Theorems.InnerStepFloatSubset
public import CORALean.ContDynamics.NonlinearSys.Theorems.ReachSetExactSubsetReachSetExactAdd
public import CORALean.ContSet.Interval.Float.Theorems.HoldsRowsSound

@[expose] public section

/-!
# The inner reach in floats holds reachable states only

The loop of [1, Alg. 1], steps of `innerStepFloat_subset_reachSetExact` one after the other: every
state of the polytope `j` is reached at `j Δt` from the start polytope under the constant input `u`,
so under any input set that holds it. CORA.cpp's `alg::InnerMinkdiff`, each step from the polytope
of the one before with its own error guess, matrices and boxes; `Interval.holdsRows` proves the
boxes.

## Inputs
* `p` – depth of the elementary functions
* `g` – trees of the system
* `sys` – system
* `u` – constant input
* `options` – options of the linear step
* `enlarge` – enlargement of the error
* `fuel` – iteration bound
* `N` – number of steps
* `C` – normals of the polytopes
* `d` – offsets of the polytopes
* `X` – boxes of the polytopes
* `Y` – boxes of the polytopes before the last correction
* `err` – the abstraction errors the steps start from
* `M` – computed exponentials
* `K` – computed inverses of the exponentials

## Hypotheses
* `hg` – the trees denote the system
* `hX` – every box is proved to hold its polytope
* `hstep` – every step returns the next polytope

## Conclusion
* every polytope lies in the exact reachable set at its time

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

open CORALean.Float FloatOps SoundFloatArithmetic ContSetLike Set Matrix MeasureTheory

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.innerReachFloat_subset_reachSetExact {p : ℕ} {g : Fin n → DynExpr 𝕋}
    {sys : NonlinearSys n m} (hg : ∀ z v, sys.f z v = fun i => (g i).eval z v) {u : Vec 𝕋 m}
    {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋} {fuel N : ℕ} {C : ℕ → Mat 𝕋 k n}
    {d : ℕ → Vec 𝕋 k} {X Y : ℕ → Interval (Vec 𝕋 n)} {err : ℕ → Vec 𝕋 n} {M K : ℕ → Mat 𝕋 n n}
    (hX : ∀ j < N, (X j).holdsRows (C j) (d j) = true)
    (hstep : ∀ j < N, ∃ E ∈ NonlinearSys.innerErrorFloat p g u options enlarge fuel (X j) (err j),
      ∃ R ∈ NonlinearSys.innerCutFloat E.1 (M j) (K j) options.Δt (C j) (d j) (X j) E.2.1
          E.2.2.1.interval (Y j),
        (Y j).holdsRows R.normal R.offset₀ = true ∧
          C (j + 1) = R.normal ∧ d (j + 1) = R.offset) : -- --- CONCL ---
    ∀ j ≤ N, {y | ∀ i, (toRealMat (C j) *ᵥ y) i ≤ toReal (d j i)} ⊆
      sys.reachSetExact (S := ExactSet) (Icc 0 (j * toReal options.Δt))
        {x | ∀ i, (toRealMat (C 0) *ᵥ x) i ≤ toReal (d 0 i)} {toRealVec u}
        (j * toReal options.Δt) := by -- --- PROOF ---
  intro j
  induction j with
  | zero =>
    -- the start states are reached at `0`: there the constant is a run
    intro _ y hy
    rw [Nat.cast_zero, zero_mul]
    refine ⟨fun _ => y, fun _ => toRealVec u, ⟨hy, fun _ _ => rfl, aestronglyMeasurable_const,
      fun _ _ => intervalIntegrable_const, continuousOn_const, fun t ht => ?_, fun _ _ => rfl⟩, rfl⟩
    rw [Icc_self, mem_singleton_iff] at ht
    subst ht
    simp
  | succ j ih =>
    intro hj
    obtain ⟨E, hE, R, hR, hY, hC, hd⟩ := hstep j (by omega)
    have hΔt := (NonlinearSys.innerErrorFloat_mem hg E hE).1
    -- the step from the polytope `j`, appended to the runs that reach it
    have h1 := NonlinearSys.innerStepFloat_subset_reachSetExact hg
      (Interval.holdsRows_sound (hX j (by omega))) E hE R hR (Interval.holdsRows_sound hY)
    have h2 := sys.reachSetExact_subset_reachSetExact_add _ _ (toRealVec u)
      (mul_nonneg (Nat.cast_nonneg j) hΔt.le) hΔt.le (ih (by omega))
    rw [hC, hd, Nat.cast_succ, add_mul, one_mul]
    exact h1.trans h2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
