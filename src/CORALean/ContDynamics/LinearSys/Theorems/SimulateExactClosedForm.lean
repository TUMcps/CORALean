module

public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpAugmented
public import CORALean.ContDynamics.LinearSys.Operations.SimulateExact
public import CORALean.ContDynamics.LinearSys.Theorems.ExpIntegralMulVec
public import CORALean.Global.Float.Instances.Real.Instances

@[expose] public section

/-!
# The points of the default simulation are those of the exact solution

`simulateExact` maps the state with the input appended by the matrix of a step. With that matrix the
exponential of `[A B; 0 0] Δt`, the `j`-th point holds the state at `t = jΔt` of `x' = Ax + Bu`
with the constant input `u` and `x(0) = x₀`, over the reals. Without an input `m = 0`.

## Inputs
* `A` – system matrix
* `B` – input matrix
* `Δt` – time step
* `x₀` – start point
* `u` – constant input
* `k` – number of steps

## Hypotheses
* `hΔt` – time step non-negative

## Conclusion
* every point is the variation-of-constants solution at its time
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Real FloatOps Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Over the reals the rounded sum is the sum. -/
private theorem aux_sumDown : ∀ {k : ℕ} (f : Fin k → ℝ), sumDown f = ∑ i, f i
  | 0, _ => by simp [sumDown, FloatOps.zero]
  | k + 1, f => by
    rw [sumDown, Fin.sum_univ_succ, aux_sumDown]
    rfl

/-- Over the reals the run is that of the powers. -/
private theorem aux_run {N : ℕ} (E : Matrix (Fin N) (Fin N) ℝ) :
    ∀ (k j : ℕ) (z w : Vec ℝ N), (LinearSys.simulateExact E z k)[j]? = some w →
      w = E ^ j *ᵥ z
  | 0, 0, z, w, h => by
    simp only [LinearSys.simulateExact, List.getElem?_cons_zero, Option.some.injEq] at h
    simp [← h]
  | 0, j + 1, z, w, h => by simp [LinearSys.simulateExact] at h
  | k + 1, 0, z, w, h => by
    simp only [LinearSys.simulateExact, List.getElem?_cons_zero, Option.some.injEq] at h
    simp [← h]
  | k + 1, j + 1, z, w, h => by
    have e : mulVecDown E z = E *ᵥ z := funext fun i => aux_sumDown _
    rw [LinearSys.simulateExact, List.getElem?_cons_succ, e] at h
    rw [aux_run E k j _ w h, mulVec_mulVec, ← pow_succ]


-- =======================================  MAIN THEOREM  ======================================= --

/-- Every point of the default simulation is the exact solution at its time. -/
theorem LinearSys.simulateExact_closedForm (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt) (x₀ : Vec ℝ n) (u : Vec ℝ m)
    (k : ℕ) : -- --- CONCL ---
    ∀ (j : ℕ) (z : Vec ℝ (n + m)),
      (LinearSys.simulateExact
        ((exp (Δt • fromBlocks A B 0 0)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
        (Fin.append x₀ u) k)[j]? = some z →
      (fun i => z (Fin.castAdd m i))
        = exp (((j : ℝ) * Δt) • A) *ᵥ x₀
          + ∫ σ in (0 : ℝ)..((j : ℝ) * Δt), exp (σ • A) *ᵥ (B *ᵥ u) := by -- --- PROOF ---
  intro j z hz
  set N := fromBlocks A B (0 : Matrix (Fin m) (Fin n) ℝ) 0 with hN
  -- the `j`-th power of the matrix of a step is the exponential at `jΔt`
  have hpow : ((exp (Δt • N)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) ^ j
      = (exp (((j : ℝ) * Δt) • N)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    have h := map_pow (reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := n) (n := m))) (exp (Δt • N)) j
    have e : exp (((j : ℝ) * Δt) • N) = exp (Δt • N) ^ j := by
      rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [e]
    simpa [coe_reindexAlgEquiv, reindex_apply] using h.symm
  rw [aux_run _ k j _ z hz, hpow, submatrix_mulVec_equiv]
  -- the appended point, read by blocks
  have happ : Fin.append x₀ u ∘ (finSumFinEquiv.symm).symm = Sum.elim x₀ u := by
    funext s
    cases s <;> simp
  rw [happ, hN, Real.MatExp.exp_augmented, fromBlocks_mulVec,
    ← Real.MatExp.expIntegral_mulVec A (B *ᵥ u) (by positivity), mulVec_mulVec]
  funext i
  simp

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
