module

public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.PeanoBakerMemFamily
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Peano–Baker terms through any sets that hold the products of the matrix

If a closed convex set `P` holds every product of `k` values of `r A`, the `k`-th term applied to a
vector is `t^k/(k! r^k)` times `N v` with `N ∈ P`, and the `k`-th term of an input lies in
`t^{k+1}/((k+1)! r^k)` times the closed convex hull of `P` applied to the input values.

## Inputs
* `A` – time-varying matrix
* `c` – norm bound
* `r` – step
* `P` – set of matrices
* `k` – order

## Hypotheses
* `hA` – matrix entries integrable
* `hc` – matrix norm bounded
* `hr` – step positive
* `hPc` – set convex
* `hPk` – set closed
* `hP` – the set holds every product of `k` values of `r A`

## Conclusion
* the terms of a vector and of an input, in the scaled set
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Matrix MeasureTheory Filter NormedSpace Pointwise

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.peanoBaker_mem_products {A : ℝ → Mat ℝ n n}
    (hA : ∀ i j a b, IntervalIntegrable (fun s => A s i j) volume a b)
    {c : ℝ} (hc : ∀ s, ‖A s‖ ≤ c) {r : ℝ} (hr : 0 < r) {P : Set (Mat ℝ n n)} (hPc : Convex ℝ P)
    (hPk : IsClosed P) (k : ℕ)
    (hP : ∀ s : List ℝ, s.length = k → (s.map fun σ => r • A σ).prod ∈ P) : -- --- CONCL ---
    (∀ (v : Vec ℝ n) (t : ℝ), 0 ≤ t → ∃ N ∈ P,
      MatExp.peanoBakerTerm A k t *ᵥ v = (t ^ k / (Nat.factorial k * r ^ k)) • (N *ᵥ v)) ∧
    ∀ {u : ℝ → Vec ℝ n}, (∀ a b, IntervalIntegrable u volume a b) → ∀ {U : Set (Vec ℝ n)} {t : ℝ},
      0 ≤ t → (∀ s ∈ Set.Icc 0 t, u s ∈ U) →
        MatExp.peanoBakerInputTerm A u k t ∈ (t ^ (k + 1) / (Nat.factorial (k + 1) * r ^ k)) •
          closure (convexHull ℝ {z | ∃ N ∈ P, ∃ v ∈ U, z = N *ᵥ v}) := by -- --- PROOF ---
  -- the products of `j` values of `A`, and their closed convex hull
  set Q : ℕ → Set (Mat ℝ n n) := fun j => {M | ∃ s : List ℝ, s.length = j ∧ M = (s.map A).prod}
  set 𝒞 : ℕ → Set (Mat ℝ n n) := fun j => closure (convexHull ℝ (Q j)) with h𝒞
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  have hnorm : ∀ s : List ℝ, ‖(s.map A).prod‖ ≤ c ^ s.length * ‖(1 : Mat ℝ n n)‖ := by
    intro s
    induction s with
    | nil => simp
    | cons σ s ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ', mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul (hc σ) ih (norm_nonneg _) hc0)
  have hcpt : ∀ j, IsCompact (𝒞 j) := fun j => by
    have hb : Bornology.IsBounded (Q j) := by
      refine (Metric.isBounded_closedBall (x := (0 : Mat ℝ n n))
        (r := c ^ j * ‖(1 : Mat ℝ n n)‖)).subset ?_
      rintro _ ⟨s, rfl, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact hnorm s
    exact Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (isBounded_convexHull.mpr hb).closure
  -- a member of `A` carries the hull one order up
  have hstep : ∀ j s, ∀ N ∈ 𝒞 j, A s * N ∈ 𝒞 (j + 1) := by
    intro j σ N hN
    set f : Mat ℝ n n →ₗ[ℝ] Mat ℝ n n := LinearMap.mulLeft ℝ (A σ) with hf
    have hfQ : f '' Q j ⊆ Q (j + 1) := by
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨σ :: s, by simp [hs], by simp [hf]⟩
    have hsub : f '' 𝒞 j ⊆ 𝒞 (j + 1) := by
      refine (image_closure_subset_closure_image f.continuous_of_finiteDimensional).trans
        (closure_mono ?_)
      rw [f.image_convexHull]
      exact convexHull_mono hfQ
    exact hsub ⟨N, hN, rfl⟩
  have h1 : (1 : Mat ℝ n n) ∈ 𝒞 0 :=
    subset_closure (subset_convexHull ℝ _ ⟨[], rfl, rfl⟩)
  -- times `r^k` the hull lies in `P`
  have hsmul : ∀ s : List ℝ, (s.map fun σ => r • A σ).prod = r ^ s.length • (s.map A).prod := by
    intro s
    induction s with
    | nil => simp
    | cons σ s ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons,
        pow_succ', smul_mul_smul_comm]
  have h𝒞P : ∀ N ∈ 𝒞 k, r ^ k • N ∈ P := by
    have hsub : 𝒞 k ⊆ (fun N => r ^ k • N) ⁻¹' P := by
      refine closure_minimal (convexHull_min ?_
        (hPc.linear_preimage (r ^ k • LinearMap.id))) (hPk.preimage (continuous_const_smul _))
      rintro _ ⟨s, rfl, rfl⟩
      show r ^ s.length • (s.map A).prod ∈ P
      rw [← hsmul]
      exact hP s rfl
    exact fun N hN => hsub hN
  -- the family gives the two terms
  have hfam := MatExp.peanoBaker_mem_family hA h1 hstep
  have hrk : r ^ k ≠ 0 := pow_ne_zero _ hr.ne'
  refine ⟨fun v t ht => ?_, fun {u} hu {U t} ht huU => ?_⟩
  · obtain ⟨N, hN, h⟩ := hfam.1 (fun j => (convex_convexHull ℝ _).closure) hcpt v k t ht
    refine ⟨r ^ k • N, h𝒞P N hN, ?_⟩
    rw [h, Matrix.smul_mulVec, smul_smul]
    congr 1
    field_simp
  · have h := hfam.2 hu ht huU k t ⟨ht, le_rfl⟩
    set G : Set (Vec ℝ n) := {z | ∃ N ∈ P, ∃ v ∈ U, z = N *ᵥ v}
    have hsub : closure (convexHull ℝ {z | ∃ N ∈ 𝒞 k, ∃ v ∈ U, z = N *ᵥ v})
        ⊆ (r ^ k)⁻¹ • closure (convexHull ℝ G) := by
      rw [← closure_smul₀, ← convexHull_smul]
      refine closure_mono (convexHull_mono ?_)
      rintro _ ⟨N, hN, v, hv, rfl⟩
      refine ⟨(r ^ k • N) *ᵥ v, ⟨_, h𝒞P N hN, v, hv, rfl⟩, ?_⟩
      show (r ^ k)⁻¹ • ((r ^ k • N) *ᵥ v) = N *ᵥ v
      rw [Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hrk, one_smul]
    -- a point of the scaled hull
    obtain ⟨z, hz, he⟩ := h
    obtain ⟨y, hy, rfl⟩ := hsub hz
    refine ⟨y, hy, ?_⟩
    rw [← he]
    simp only [smul_smul]
    congr 1
    field_simp

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
