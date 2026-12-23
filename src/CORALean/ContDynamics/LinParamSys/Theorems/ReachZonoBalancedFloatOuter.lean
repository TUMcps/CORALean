module

public import CORALean.ContDynamics.LinParamSys.Operations.ReachZonoBalancedFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.ReachZonoStateFloatOuter
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ScaleConjMatZonoFloatMem
public import CORALean.ContSet.Zonotope.Float.Theorems.DivRowsOuter

@[expose] public section

/-!
# `LinParamSys.reachZonoBalancedFloat` holds every run with a constant parameter

With a run `x` of a member `A`, `y = S⁻¹ x` is a run of `S⁻¹ A S` from `S⁻¹ x(0)` under `S⁻¹ v`: the
rows of the integral equation are divided by the scales. The sets of the balanced system hold `y`
(`LinParamSys.reachZonoStateFloat_outer`), so their images under `S` hold `x = S y`.

## Inputs
* `s` – scales of the states
* `Z` – matrix zonotope of the system
* `X₀` – initial set
* `V` – input set in the state space
* `Δt` – step size
* `η₀` – Taylor order
* `ρ` – zonotope order
* `N` – number of steps
* `H` – time horizon of the runs

## Hypotheses
* `hΔt` – step positive
* `hH` – the steps end by the horizon

## Conclusion
* the returned sets hold every run of every member, at each step's end and at every time of it
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float
open Matrix ContSet ContSetLike MeasureTheory FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A vector divided entry by entry. -/
private noncomputable def aux_div (s : Vec ℝ n) (hs : ∀ i, s i ≠ 0) : Vec ℝ n ≃L[ℝ] Vec ℝ n :=
  ContinuousLinearEquiv.piCongrRight fun i =>
    ContinuousLinearEquiv.smulLeft (Units.mk0 (s i)⁻¹ (inv_ne_zero (hs i)))

private theorem aux_div_apply (s : Vec ℝ n) (hs : ∀ i, s i ≠ 0) (v : Vec ℝ n) :
    aux_div s hs v = fun i => v i / s i := by
  ext i
  show (s i)⁻¹ • v i = _
  rw [smul_eq_mul, inv_mul_eq_div]

/-- The divided image is that of the conjugate at the divided vector. -/
private theorem aux_div_mulVec (s : Vec ℝ n) (hs : ∀ i, s i ≠ 0) (A : Mat ℝ n n)
    (v : Vec ℝ n) : -- --- CONCL ---
    aux_div s hs (A *ᵥ v)
      = Real.MatExp.scaleConj s A *ᵥ aux_div s hs v := by -- --- PROOF ---
  have h : ∀ w, aux_div s hs w = diagonal (fun i => (s i)⁻¹) *ᵥ w := fun w => by
    rw [aux_div_apply]
    ext i
    rw [Matrix.mulVec_diagonal, inv_mul_eq_div]
  have h1 : diagonal s * diagonal (fun i => (s i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hs i))
  rw [h, h, Real.MatExp.scaleConj, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, h1,
    Matrix.mul_one]

/-- The run in balanced states. -/
private theorem aux_balanced {Z : Zonotope (Mat 𝕋 n n)} {X₀ V : Zonotope (Vec 𝕋 n)} {s : Vec 𝕋 n}
    (hs : ∀ i, 0 < toReal (s i)) {T : Set ℝ} {A : Mat ℝ n n} {x u : ℝ → Vec ℝ n}
    (traj : (LinParamSys.canonical (𝕄 := 𝕄𝒵[𝕋]) Z).IsCanonicalConstTrajectory (S := 𝒵[𝕋])
      T X₀ V x u A) : -- --- CONCL ---
    (LinParamSys.canonical (𝕄 := 𝕄𝒵[𝕋]) (MatExp.scaleConjMatZono s Z)).IsCanonicalConstTrajectory
      (S := 𝒵[𝕋]) T (Zonotope.divRows s X₀) (Zonotope.divRows s V)
      (fun t => aux_div (toRealVec s) (fun i => (hs i).ne') (x t))
      (fun t => aux_div (toRealVec s) (fun i => (hs i).ne') (u t))
      (Real.MatExp.scaleConj (toRealVec s) A) := by -- --- PROOF ---
  set L := aux_div (toRealVec s) fun i => (hs i).ne' with hL
  have hmem : ∀ {W : Zonotope (Vec 𝕋 n)} {v : Vec ℝ n}, v ∈ W.toSet →
      L v ∈ (Zonotope.divRows s W).toSet := fun hv => by
    rw [hL, aux_div_apply]
    exact Zonotope.divRows_outer hs _ hv
  refine ⟨hmem traj.init, fun t ht => hmem (traj.input t ht),
    MatExp.scaleConj_mem_scaleConjMatZono hs Z traj.param,
    L.continuous.comp_aestronglyMeasurable traj.meas, L.continuous.comp_continuousOn traj.cont,
    fun t ht => ?_⟩
  -- the integral equation, divided row by row
  have hrow : ∀ σ, Real.MatExp.scaleConj (toRealVec s) A *ᵥ L (x σ) + L (u σ)
      = L (A *ᵥ x σ + u σ) := fun σ => by rw [map_add, hL, aux_div_mulVec]
  have hint : ∀ g : ℝ → Vec ℝ n, ∫ σ in (0:ℝ)..t, L (g σ) = L (∫ σ in (0:ℝ)..t, g σ) := fun g => by
    rw [intervalIntegral, intervalIntegral, map_sub, L.integral_comp_comm, L.integral_comp_comm]
  show L (x t) = L (x 0) + ∫ σ in (0:ℝ)..t,
    (Real.MatExp.scaleConj (toRealVec s) A *ᵥ L (x σ) + L (u σ))
  simp only [hrow]
  rw [hint, ← map_add, ← traj.flow t ht]


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.reachZonoBalancedFloat_outer [ToRat 𝕋] {s : Vec 𝕋 n}
    {Z : Zonotope (Mat 𝕋 n n)} {X₀ V : Zonotope (Vec 𝕋 n)} {Δt : 𝕋} {η₀ ρ N : ℕ} {H : ℝ}
    (hΔt : 0 < toReal Δt)
    (hH : (N : ℝ) * toReal Δt ≤ H) : -- --- CONCL ---
    ∀ Rs ∈ LinParamSys.reachZonoBalancedFloat s Z X₀ V Δt η₀ ρ N, Rs.length = N ∧
      ∀ {A : Mat ℝ n n} {x u : ℝ → Vec ℝ n},
        (LinParamSys.canonical (𝕄 := 𝕄𝒵[𝕋]) Z).IsCanonicalConstTrajectory (S := 𝒵[𝕋])
          (Set.Icc 0 H) X₀ V x u A →
        ∀ (k : ℕ) (hk : k < Rs.length), x (((k : ℝ) + 1) * toReal Δt) ∈ Rs[k].Rtp.toSet ∧
          ∀ t ∈ Set.Icc ((k : ℝ) * toReal Δt) (((k : ℝ) + 1) * toReal Δt),
            x t ∈ Rs[k].Rti.toSet := by -- --- PROOF ---
  intro Rs (h : LinParamSys.reachZonoBalancedFloat s Z X₀ V Δt η₀ ρ N = some Rs)
  simp only [LinParamSys.reachZonoBalancedFloat, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, hs, Rs', hRs, rfl⟩ := h
  have hs' : ∀ i, 0 < toReal (s i) := fun i => by
    have hall : (List.finRange n).all (fun i => ltStrict FloatOps.zero (s i)) = true := by
      by_contra h0
      simp [guard, h0] at hs
    have h := List.all_eq_true.mp hall i (List.mem_finRange i)
    simpa [toReal_zero] using toReal_lt_of_ltStrict h
  obtain ⟨hlen, hall⟩ := LinParamSys.reachZonoStateFloat_outer hΔt hH Rs' hRs
  refine ⟨by rw [List.length_map, hlen], fun {A x u} traj k hk => ?_⟩
  rw [List.length_map] at hk
  have hk' := hall (aux_balanced hs' traj) k hk
  -- back to the given states
  have hback : ∀ {R : Zonotope (Vec 𝕋 n)} {v : Vec ℝ n},
      aux_div (toRealVec s) (fun i => (hs' i).ne') v ∈ R.toSet →
      v ∈ (Mtimes.mtimes (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) (diagonalBlock s) R).toSet := by
    intro R v hv
    refine Mtimes.mtimes_outer (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) (diagonalBlock s) R
      (Set.mem_iUnion₂.mpr ⟨_, rfl, _, hv, ?_⟩)
    show toRealMat (diagonalBlock s) *ᵥ _ = v
    rw [aux_div_apply]
    ext i
    have hd : toRealMat (diagonalBlock s) = diagonal (toRealVec s) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [toRealMat, diagonalBlock, toRealVec]
      · simp [toRealMat, diagonalBlock, hab, toReal_zero]
    rw [hd, Matrix.mulVec_diagonal]
    exact mul_div_cancel₀ _ (hs' i).ne'
  simp only [List.getElem_map]
  exact ⟨hback hk'.1, fun t ht => hback (hk'.2 t ht)⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
