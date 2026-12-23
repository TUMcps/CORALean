module

public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ContinuousPeanoBakerTerm
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.IntervalIntegrableMulPeanoBakerTerm
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.IntervalIntegrableMulVec

@[expose] public section

/-!
# The Peano–Baker terms applied to a vector

`P_k(s) v` is continuous in `s`, and `P_{k+1}(s) v = ∫₀ˢ A(σ) (P_k(σ) v) dσ`: the recursion of the
terms, whose integral is entry by entry, read as an integral of vectors.

## Inputs
* `A` – time-varying matrix
* `k` – term index
* `v` – vector

## Hypotheses
* `hA` – matrix entries integrable

## Conclusion
* the term applied to the vector is continuous, and the next one its integral against `A`
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Matrix MeasureTheory

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A coordinate of an integral is the integral of the coordinate. -/
private theorem aux_pb_integral_apply {f : ℝ → Vec ℝ n} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin n) :
    (∫ s in a..b, f s) i = ∫ s in a..b, f s i :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).intervalIntegral_comp_comm
    hf).symm

/-- A term applied to a fixed vector is continuous in time. -/
private theorem aux_pb_continuous_mulVec {A : ℝ → Mat ℝ n n}
    (hA : ∀ i j a b, IntervalIntegrable (fun s => A s i j) volume a b) (k : ℕ) (v : Vec ℝ n) :
    Continuous fun σ => MatExp.peanoBakerTerm A k σ *ᵥ v := by
  refine continuous_pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ =>
    (MatExp.continuous_peanoBakerTerm hA k i j).mul continuous_const

/-- The recursion read on a vector: `P_{k+1}(s) v = ∫₀ˢ A(σ) (P_k(σ) v) dσ`. -/
private theorem aux_pb_succ_mulVec {A : ℝ → Mat ℝ n n}
    (hA : ∀ i j a b, IntervalIntegrable (fun s => A s i j) volume a b) (k : ℕ) (s : ℝ)
    (v : Vec ℝ n) : -- --- CONCL ---
    MatExp.peanoBakerTerm A (k + 1) s *ᵥ v
      = ∫ σ in (0:ℝ)..s, A σ *ᵥ (MatExp.peanoBakerTerm A k σ *ᵥ v) := by -- --- PROOF ---
  funext i
  rw [aux_pb_integral_apply
    (MatExp.intervalIntegrable_mulVec hA (aux_pb_continuous_mulVec hA k v).continuousOn) i]
  simp only [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, MatExp.peanoBakerTerm, Matrix.of_apply]
  -- the coordinate sum and the integral commute, each summand integrable
  rw [intervalIntegral.integral_finsetSum fun j _ =>
    (MatExp.intervalIntegrable_mul_peanoBakerTerm hA k i j 0 s).mul_const _]
  exact Finset.sum_congr rfl fun j _ => (intervalIntegral.integral_mul_const _ _).symm


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.peanoBakerTerm_mulVec {A : ℝ → Mat ℝ n n}
    (hA : ∀ i j a b, IntervalIntegrable (fun s => A s i j) volume a b) (k : ℕ)
    (v : Vec ℝ n) :
    (Continuous fun σ => MatExp.peanoBakerTerm A k σ *ᵥ v) ∧
      ∀ s, MatExp.peanoBakerTerm A (k + 1) s *ᵥ v
        = ∫ σ in (0:ℝ)..s, A σ *ᵥ (MatExp.peanoBakerTerm A k σ *ᵥ v) :=
  ⟨aux_pb_continuous_mulVec hA k v, fun s => aux_pb_succ_mulVec hA k s v⟩

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
