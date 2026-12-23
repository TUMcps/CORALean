module

public import CORALean.ContDynamics.LinearSys.LinearSys

@[expose] public section

/-!
# A run of a system read in other units is a run of the scaled system

With `x = S z`, `S` invertible and diagonal, a run `x` of `sys` gives the run `z = S⁻¹ x` of the
system with `A' = S⁻¹ A S`, `B' = S⁻¹ B`, `c' = S⁻¹ c`, `E' = S⁻¹ E` and `C' = C S`, under the
same inputs, disturbances and noise, with the same outputs. So an enclosure of the scaled system's
outputs encloses the outputs of `sys`.

## Inputs
* `sys` – the system
* `s` – the diagonal of `S`
* `A` – scaled state matrix
* `B` – scaled input matrix
* `c` – scaled constant input
* `E` – scaled disturbance matrix
* `C` – scaled output matrix
* `T` – time set
* `X₀` – start set
* `X₀'` – a start set of the scaled system
* `U` – input set
* `W` – disturbance set
* `V` – noise set
* `x` – state run
* `u` – the run's input
* `w` – disturbance
* `v` – noise
* `y` – the run's output

## Hypotheses
* `hs` – no entry of `s` is zero
* `hA` – `A' = S⁻¹ A S`
* `hB` – `B' = S⁻¹ B`
* `hc` – `c' = S⁻¹ c`
* `hE` – `E' = S⁻¹ E`
* `hC` – `C' = C S`
* `hX` – `X₀'` holds `S⁻¹ z` for every `z ∈ X₀`
* `traj` – a run of `sys`

## Conclusion
* `S⁻¹ x` is a run of the scaled system with the same input, disturbance, noise and output
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix ContSetLike Scalar MeasureTheory

variable {n : ℕ} {𝕋 : Type} [Scalar 𝕋]
variable {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)]


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.IsTrajectory.diagScaling {sys : LinearSys 𝕋 n} (s : Fin n → ℝ)
    (hs : ∀ i, s i ≠ 0) {A : Mat 𝕋 n n} {B : Mat 𝕋 n sys.m} {c : Vec 𝕋 n} {E : Mat 𝕋 n sys.r}
    {C : Mat 𝕋 sys.q n}
    (hA : toRealMat A = diagonal (fun i => (s i)⁻¹) * toRealMat sys.A * diagonal s)
    (hB : toRealMat B = diagonal (fun i => (s i)⁻¹) * toRealMat sys.B)
    (hc : toRealVec c = diagonal (fun i => (s i)⁻¹) *ᵥ toRealVec sys.c)
    (hE : toRealMat E = diagonal (fun i => (s i)⁻¹) * toRealMat sys.E)
    (hC : toRealMat C = toRealMat sys.C * diagonal s)
    {T : Set ℝ} {X₀ X₀' : S n} {U : S sys.m} {W : S sys.r} {V : S sys.s} {x : ℝ → Vec ℝ n}
    {u : ℝ → Vec ℝ sys.m} {w : ℝ → Vec ℝ sys.r} {v : ℝ → Vec ℝ sys.s} {y : ℝ → Vec ℝ sys.q}
    (hX : ∀ z ∈ toSet X₀, (diagonal (fun i => (s i)⁻¹) *ᵥ z : Vec ℝ n) ∈ toSet X₀')
    (traj : sys.IsTrajectory T X₀ U W V x u w v y) : -- --- CONCL ---
    ({ sys with A := A, B := B, c := c, E := E, C := C } : LinearSys 𝕋 n).IsTrajectory T X₀' U W V
      (fun t => diagonal (fun i => (s i)⁻¹) *ᵥ x t) u w v y := by -- --- PROOF ---
  -- `S⁻¹` and `S`
  set D : Matrix (Fin n) (Fin n) ℝ := diagonal s with hD
  set Di : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => (s i)⁻¹ with hDi
  have h₁ : D * Di = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hs i))
  have h₂ : Di * D = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => inv_mul_cancel₀ (hs i))
  have hback : ∀ z : Vec ℝ n, D *ᵥ (Di *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, h₁, Matrix.one_mulVec]
  let F : Vec ℝ n ≃L[ℝ] Vec ℝ n :=
    (Matrix.toLinearEquiv' Di (invertibleOfRightInverse Di D h₂)).toContinuousLinearEquiv
  have hF : ∀ z : Vec ℝ n, F z = Di *ᵥ z := fun z => rfl
  -- the constraints are the same, the state is read in the new units
  refine
    { init := hX _ traj.init
      input := traj.input
      dist := traj.dist
      noise := traj.noise
      meas := traj.meas
      measDist := traj.measDist
      cont := F.continuous.comp_continuousOn traj.cont
      flow := fun t ht => ?_
      output := fun t ht => ?_ }
  · -- `S⁻¹` goes through the integral
    show Di *ᵥ x t = Di *ᵥ x 0 + ∫ r in (0:ℝ)..t, (toRealMat A *ᵥ (Di *ᵥ x r)
      + toRealMat B *ᵥ u r + toRealVec c + toRealMat E *ᵥ w r)
    have hcomm : ∀ f : ℝ → Vec ℝ n, ∫ r in (0:ℝ)..t, F (f r) = F (∫ r in (0:ℝ)..t, f r) :=
      fun f => by simp only [intervalIntegral, F.integral_comp_comm, map_sub]
    conv_lhs => rw [traj.flow t ht, Matrix.mulVec_add, ← hF (∫ r in (0:ℝ)..t, _), ← hcomm]
    refine congrArg₂ _ rfl (intervalIntegral.integral_congr fun r _ => ?_)
    simp only [hF, hA, hB, hc, hE, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, hback]
  · -- `C S S⁻¹ = C`
    have h := traj.output t ht
    show y t = toRealMat C *ᵥ (Di *ᵥ x t) + toRealMat sys.D *ᵥ u t + toRealVec sys.k
      + toRealMat sys.F *ᵥ v t
    rw [hC, ← Matrix.mulVec_mulVec, hback]
    exact h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
