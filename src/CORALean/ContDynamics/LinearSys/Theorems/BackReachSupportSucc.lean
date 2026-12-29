module

public import CORALean.ContDynamics.LinearSys.Operations.InputReach
public import CORALean.ContDynamics.LinearSys.Theorems.ExpIntegralMemInputReach
public import CORALean.ContDynamics.LinearSys.Theorems.IntervalIntegrableExpSubMulVec
public import CORALean.ContDynamics.LinearSys.Theorems.PropagateInputReach

@[expose] public section

/-!
# One more step of the offsets of a backward set

The set of [1, Prop. 3] from outside, by its halfspaces. Suppose some input `p` of the first
`k` steps takes at least `d - o - c q` off the row `c` whatever the disturbance `q` does. An input
`u`, constant over the next step, takes off `c e^{A k h} T u`, `T = ∫₀ʰ e^{As} ds`, and the
disturbance gives back at most `h J`, where `J` bounds `-c e^{A k h} e^{As} w` over the step. That
curve bends away from the line between its ends by at most `h²/8` times its second derivative.

## Inputs
* `sys` – linear system
* `U` – input set
* `W` – disturbance set
* `c` – normal of the target
* `d` – offset of the target
* `o` – offset after `k` steps
* `h` – step size
* `J` – bound of the disturbance over the next step
* `k` – number of steps
* `u` – constant input of the next step

## Hypotheses
* `hh` – the step is not negative
* `hU` – the input set is bounded
* `hu` – the input is admissible
* `hW` – the disturbance set is bounded
* `hWne` – the disturbance set is not empty
* `hJ` – the bound holds over the step
* `hp` – the offset holds after `k` steps

## Conclusion
* the offset less the input and more the disturbance holds after one more step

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

open CORALean.Real
open Matrix ContSetLike Scalar NormedSpace MeasureTheory Pointwise

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ} {𝕋 : Type} [Scalar 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The bound of the disturbance over one step, integrated. -/
private theorem aux_step_le (sys : LinearSys 𝕋 n) {W : Set (Vec ℝ n)} (hW : Bornology.IsBounded W)
    (a : Vec ℝ n) {h J : ℝ} (hh : 0 ≤ h)
    (hJ : ∀ σ ∈ Set.Icc 0 h, ∀ w ∈ W, a ⬝ᵥ (exp (σ • toRealMat sys.A) *ᵥ w) ≤ J) : -- --- CONCL ---
    ∀ q ∈ sys.inputReach (S := ExactSet) W h, a ⬝ᵥ q ≤ h * J := by -- --- PROOF ---
  rintro q ⟨w, hw, hmeas, rfl⟩
  -- the dot product through the integral
  set L : Vec ℝ n →L[ℝ] ℝ := ∑ i, a i • ContinuousLinearMap.proj i with hL
  have hLw : ∀ x, L x = a ⬝ᵥ x := fun x => by simp [hL, dotProduct]
  have hint := intervalIntegrable_expSub_mulVec (S := ExactSet) (U := W)
    (A := toRealMat sys.A) (c := h) hh hW hw hmeas
  rw [← hLw, ← L.intervalIntegral_comp_comm hint]
  calc (∫ s in (0:ℝ)..h, L (exp ((h - s) • toRealMat sys.A) *ᵥ w s))
      ≤ ∫ _ in (0:ℝ)..h, J := intervalIntegral.integral_mono_on hh
        ⟨L.integrable_comp hint.1, L.integrable_comp hint.2⟩ intervalIntegrable_const
        fun s hs => by
          rw [hLw]
          exact hJ (h - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ (hw s hs)
    _ = h * J := by simp


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.backReach_support_succ (sys : LinearSys 𝕋 n) {U W : Set (Vec ℝ n)} {c : Vec ℝ n}
    {d o h J : ℝ} {k : ℕ} {u : Vec ℝ n} (hh : 0 ≤ h) (hU : Bornology.IsBounded U) (hu : u ∈ U)
    (hW : Bornology.IsBounded W) (hWne : W.Nonempty)
    (hJ : ∀ σ ∈ Set.Icc 0 h, ∀ w ∈ W, (-(c ᵥ* exp (((k : ℝ) * h) • toRealMat sys.A))) ⬝ᵥ
      (exp (σ • toRealMat sys.A) *ᵥ w) ≤ J)
    (hp : ∃ p ∈ sys.inputReach (S := ExactSet) U (k * h),
      ∀ q ∈ sys.inputReach (S := ExactSet) W (k * h), d - c ⬝ᵥ p - c ⬝ᵥ q ≤ o) : -- --- CONCL ---
    ∃ p ∈ sys.inputReach (S := ExactSet) U ((k + 1 : ℕ) * h),
      ∀ q ∈ sys.inputReach (S := ExactSet) W ((k + 1 : ℕ) * h), d - c ⬝ᵥ p - c ⬝ᵥ q
        ≤ o - (c ᵥ* exp (((k : ℝ) * h) • toRealMat sys.A)) ⬝ᵥ
          (MatExp.expIntegral (toRealMat sys.A) h *ᵥ u) + h * J := by -- --- PROOF ---
  obtain ⟨p, hp, ho⟩ := hp
  set Φ := exp (((k : ℝ) * h) • toRealMat sys.A) with hΦ
  -- the solutions of `k + 1` steps from those of `k` and of one
  have hsucc : ∀ V : Set (Vec ℝ n), Bornology.IsBounded V → V.Nonempty →
      sys.inputReach (S := ExactSet) V ((k + 1 : ℕ) * h)
        = sys.inputReach (S := ExactSet) V (k * h)
          + (fun y => Φ *ᵥ y) '' sys.inputReach (S := ExactSet) V h := by
    intro V hV hne
    rw [← sys.propagateInputSolution_inputReach (S := ExactSet) hh hV hne (k + 1),
      ← sys.propagateInputSolution_inputReach (S := ExactSet) hh hV hne k]
    rfl
  have hmul : ∀ y : Vec ℝ n, c ⬝ᵥ (Φ *ᵥ y) = (c ᵥ* Φ) ⬝ᵥ y := fun y =>
    Matrix.dotProduct_mulVec c Φ y
  -- the input `u` over the step
  refine ⟨p + Φ *ᵥ (MatExp.expIntegral (toRealMat sys.A) h *ᵥ u), ?_, ?_⟩
  · rw [hsucc U hU ⟨u, hu⟩]
    exact Set.add_mem_add hp ⟨_, sys.expIntegral_mem_inputReach (S := ExactSet) hh hu, rfl⟩
  · intro q hq
    rw [hsucc W hW hWne] at hq
    obtain ⟨q₀, hq₀, _, ⟨q₁, hq₁, rfl⟩, rfl⟩ := Set.mem_add.mp hq
    have h1 := ho q₀ hq₀
    have h2 := aux_step_le sys hW _ hh hJ q₁ hq₁
    rw [neg_dotProduct] at h2
    simp only [dotProduct_add, hmul]
    linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
