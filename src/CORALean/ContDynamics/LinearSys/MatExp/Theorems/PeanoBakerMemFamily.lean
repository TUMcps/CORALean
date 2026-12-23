module

public import CORALean.ContDynamics.LinearSys.MatExp.Definitions.PeanoBakerInputTerm
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ContinuousPeanoBakerInputTerm
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.IntegralPowDivFactorialMul
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.PeanoBakerTermMulVec
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

/-!
# The Peano–Baker terms, inside any family of sets closed under the factors

Let `𝒞 0, 𝒞 1, …` be sets of matrices with `1 ∈ 𝒞 0` and `A(σ) N ∈ 𝒞 (k+1)` for every `N ∈ 𝒞 k`: the
powers of an interval matrix, those of a matrix zonotope, or a mix of both. The `k`-th term is an
iterated integral over a simplex, that is, its volume times an average of products of `k` factors.
So `P_k(s) v` is `s^k/k!` times `N v` with an `N ∈ 𝒞 k` where these sets are convex and compact, and
`V_k(s)` is `s^{k+1}/(k+1)!` times a point of the closed convex hull of the `N u`.

## Inputs
* `A` – time-varying matrix
* `𝒞` – sets of matrices, one per order

## Hypotheses
* `hA` – matrix entries integrable
* `h1` – the identity is in the first set
* `hstep` – a factor maps each set into the next

## Conclusion
* the terms applied to a vector, and those of an input, in the scaled sets
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Matrix MeasureTheory Pointwise

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A weighted integral of points of a closed convex set is the total weight
times a point of it. -/
private theorem aux_integral_mem_smul_of_mem_smul {K : Set (Vec ℝ n)} (hK : Convex ℝ K)
    (hKc : IsClosed K) {f : ℝ → Vec ℝ n} {w : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hf : IntervalIntegrable f volume 0 s) (hw : IntervalIntegrable w volume 0 s)
    (hw0 : ∀ σ ∈ Set.Icc 0 s, 0 ≤ w σ) (hfK : ∀ σ ∈ Set.Icc 0 s, f σ ∈ w σ • K)
    (hW : 0 < ∫ σ in (0:ℝ)..s, w σ) : -- --- CONCL ---
    (∫ σ in (0:ℝ)..s, f σ) ∈ (∫ σ in (0:ℝ)..s, w σ) • K := by -- --- PROOF ---
  set W := ∫ σ in (0:ℝ)..s, w σ with hWdef
  refine ⟨W⁻¹ • ∫ σ in (0:ℝ)..s, f σ, ?_, by
    show W • (W⁻¹ • _) = _; rw [smul_smul, mul_inv_cancel₀ hW.ne', one_smul]⟩
  by_contra hout
  -- a functional cutting the average off from `K`
  obtain ⟨ℓ, a, hKa, hay⟩ := geometric_hahn_banach_closed_point hK hKc hout
  have hpt : ∀ σ ∈ Set.Icc 0 s, ℓ (f σ) ≤ w σ * a := by
    intro σ hσ
    obtain ⟨k, hk, hkf⟩ := hfK σ hσ
    rw [← hkf, map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hKa k hk).le (hw0 σ hσ)
  -- integrated, the functional stays under the weight times the cut
  have hint : ℓ (∫ σ in (0:ℝ)..s, f σ) ≤ W * a := by
    rw [← ℓ.intervalIntegral_comp_comm hf, hWdef, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on hs
      ⟨ℓ.integrable_comp hf.1, ℓ.integrable_comp hf.2⟩ (hw.mul_const a) hpt
  rw [map_smul, smul_eq_mul] at hay
  have : a < W⁻¹ * (W * a) := lt_of_lt_of_le hay
    (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hW.le))
  rw [← mul_assoc, inv_mul_cancel₀ hW.ne', one_mul] at this
  exact lt_irrefl a this

/-- Iterated integrals against `A` stay in the scaled sets of a family that `A` maps along. -/
private theorem aux_iterate {A : ℝ → Mat ℝ n n}
    (hA : ∀ i j a b, IntervalIntegrable (fun s => A s i j) volume a b) {K : ℕ → Set (Vec ℝ n)}
    (hcv : ∀ k, Convex ℝ (K k)) (hcl : ∀ k, IsClosed (K k)) (hne : ∀ k, (K k).Nonempty)
    (hmap : ∀ k s, ∀ y ∈ K k, A s *ᵥ y ∈ K (k + 1)) {w : ℕ → ℝ → Vec ℝ n}
    (hwc : ∀ k, Continuous (w k))
    (hw : ∀ k s, w (k + 1) s = ∫ σ in (0:ℝ)..s, A σ *ᵥ w k σ) {j : ℕ} {t : ℝ}
    (h0 : ∀ s ∈ Set.Icc 0 t, w 0 s ∈ (s ^ j / (Nat.factorial j : ℝ)) • K 0) (k : ℕ)
    : -- --- CONCL ---
    ∀ s ∈ Set.Icc 0 t,
      w k s ∈ (s ^ (k + j) / (Nat.factorial (k + j) : ℝ)) • K k := by -- --- PROOF ---
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    intro s hs
    rw [hw, show k + 1 + j = k + j + 1 by omega]
    rcases hs.1.eq_or_lt with h0 | hpos
    · subst h0
      simp [Set.zero_smul_set (hne _)]
    -- the integrand at `σ` is `σ^{k+j}/(k+j)!` times a point of the next set
    have hc : Continuous fun σ : ℝ => σ ^ (k + j) / (Nat.factorial (k + j) : ℝ) * 1 := by fun_prop
    have h := aux_integral_mem_smul_of_mem_smul (hcv (k + 1)) (hcl _) hs.1
      (MatExp.intervalIntegrable_mulVec hA (hwc k).continuousOn) (hc.intervalIntegrable 0 s)
      (fun σ hσ => by have := hσ.1; positivity) (fun σ hσ => by
        obtain ⟨y, hy, hyw⟩ := ih σ ⟨hσ.1, hσ.2.trans hs.2⟩
        rw [mul_one, ← hyw, Matrix.mulVec_smul]
        exact Set.smul_mem_smul_set (hmap k σ y hy))
      (by rw [MatExp.integral_pow_div_factorial_mul]; positivity)
    rwa [MatExp.integral_pow_div_factorial_mul, mul_one] at h


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.peanoBaker_mem_family {A : ℝ → Mat ℝ n n}
    (hA : ∀ i j a b, IntervalIntegrable (fun s => A s i j) volume a b)
    {𝒞 : ℕ → Set (Mat ℝ n n)} (h1 : 1 ∈ 𝒞 0)
    (hstep : ∀ k s, ∀ N ∈ 𝒞 k, A s * N ∈ 𝒞 (k + 1)) : -- --- CONCL ---
    ((∀ k, Convex ℝ (𝒞 k)) → (∀ k, IsCompact (𝒞 k)) → ∀ (v : Vec ℝ n) (k : ℕ) (s : ℝ), 0 ≤ s →
      ∃ N ∈ 𝒞 k, MatExp.peanoBakerTerm A k s *ᵥ v
        = (s ^ k / (Nat.factorial k : ℝ)) • (N *ᵥ v)) ∧
    ∀ {u : ℝ → Vec ℝ n}, (∀ a b, IntervalIntegrable u volume a b) → ∀ {U : Set (Vec ℝ n)} {t : ℝ},
      0 ≤ t → (∀ s ∈ Set.Icc 0 t, u s ∈ U) → ∀ k, ∀ s ∈ Set.Icc 0 t,
        MatExp.peanoBakerInputTerm A u k s ∈ (s ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) •
          closure (convexHull ℝ {z | ∃ N ∈ 𝒞 k, ∃ v ∈ U, z = N *ᵥ v}) := by -- --- PROOF ---
  have hne : ∀ k, (𝒞 k).Nonempty := fun k => by
    induction k with
    | zero => exact ⟨1, h1⟩
    | succ k ih => exact ⟨_, hstep k 0 _ ih.some_mem⟩
  refine ⟨fun hcv hcpt v k s hs => ?_, fun {u} hu {U} {t} ht huU => ?_⟩
  · -- the images of `v` are convex and compact too
    have hc : Continuous fun N : Mat ℝ n n => N *ᵥ v :=
      continuous_id.matrix_mulVec continuous_const
    have h := aux_iterate hA (K := fun k => (fun N => N *ᵥ v) '' 𝒞 k) (j := 0) (t := s)
      (w := fun k σ => MatExp.peanoBakerTerm A k σ *ᵥ v)
      (fun k => (hcv k).is_linear_image ⟨fun M N => Matrix.add_mulVec M N v,
        fun a M => Matrix.smul_mulVec a M v⟩)
      (fun k => ((hcpt k).image hc).isClosed) (fun k => (hne k).image _)
      (fun k σ y hy => by
        obtain ⟨N, hN, rfl⟩ := hy
        exact ⟨A σ * N, hstep k σ N hN, (Matrix.mulVec_mulVec v (A σ) N).symm⟩)
      (fun k => (MatExp.peanoBakerTerm_mulVec hA k v).1)
      (fun k σ => (MatExp.peanoBakerTerm_mulVec hA k v).2 σ)
      (fun σ _ => by simpa [MatExp.peanoBakerTerm] using ⟨1, h1, by simp⟩) k s ⟨hs, le_rfl⟩
    obtain ⟨_, ⟨N, hN, rfl⟩, hNv⟩ := h
    exact ⟨N, hN, hNv.symm⟩
  · -- the hulls are closed and convex, and `A` maps each into the next
    refine aux_iterate hA (j := 1) (w := MatExp.peanoBakerInputTerm A u)
      (K := fun k => closure (convexHull ℝ {z | ∃ N ∈ 𝒞 k, ∃ v ∈ U, z = N *ᵥ v}))
      (fun k => (convex_convexHull ℝ _).closure) (fun _ => isClosed_closure)
      (fun k => ⟨(hne k).some *ᵥ u 0, subset_closure (subset_convexHull ℝ _
        ⟨_, (hne k).some_mem, u 0, huU 0 ⟨le_rfl, ht⟩, rfl⟩)⟩) (fun k σ y hy => ?_)
      (MatExp.continuous_peanoBakerInputTerm hA hu) (fun _ _ => rfl) (fun s hs => ?_)
    · have hc : Continuous (Matrix.mulVecLin (A σ)) :=
        (Matrix.mulVecLin (A σ)).continuous_of_finiteDimensional
      have h := image_closure_subset_closure_image hc (Set.mem_image_of_mem _ hy)
      rw [LinearMap.image_convexHull] at h
      refine closure_mono (convexHull_mono ?_) h
      rintro _ ⟨_, ⟨N, hN, v, hv, rfl⟩, rfl⟩
      exact ⟨A σ * N, hstep k σ N hN, v, hv, by simp [Matrix.mulVec_mulVec]⟩
    · -- the input itself is in the hull of order `0`
      rcases hs.1.eq_or_lt with h0 | hpos
      · subst h0
        have : (closure (convexHull ℝ {z | ∃ N ∈ 𝒞 0, ∃ v ∈ U, z = N *ᵥ v})).Nonempty :=
          ⟨1 *ᵥ u 0, subset_closure (subset_convexHull ℝ _ ⟨1, h1, u 0, huU 0 ⟨le_rfl, ht⟩, rfl⟩)⟩
        simp [MatExp.peanoBakerInputTerm, Set.zero_smul_set this]
      have h := aux_integral_mem_smul_of_mem_smul (w := fun _ => (1 : ℝ))
        (K := closure (convexHull ℝ {z | ∃ N ∈ 𝒞 0, ∃ v ∈ U, z = N *ᵥ v}))
        (convex_convexHull ℝ _).closure isClosed_closure hs.1 (hu 0 s) intervalIntegrable_const
        (fun _ _ => zero_le_one) (fun σ hσ => by
          rw [one_smul]
          exact subset_closure (subset_convexHull ℝ _
            ⟨1, h1, u σ, huU σ ⟨hσ.1, hσ.2.trans hs.2⟩, by simp⟩)) (by simpa using hpos)
      simpa [MatExp.peanoBakerInputTerm] using h

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
