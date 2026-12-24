module

public import CORALean.ContDynamics.LinearSys.Operations.ReachRunNear
public import CORALean.ContDynamics.LinearSys.Theorems.InputReachMono
public import CORALean.ContDynamics.LinearSys.Theorems.IsReachStateNearInitReach
public import CORALean.ContDynamics.LinearSys.Theorems.IsReachStepNearPost
public import CORALean.ContDynamics.LinearSys.Theorems.IsTrajectorySubMemInputReachShift
public import CORALean.ContSet.Zonotope.Float.Theorems.ZeroMemOfIsCentered

@[expose] public section

/-!
# The reachable sets of the first steps: outer enclosure

Every trajectory from `X` whose input is `u₀` plus a signal in `V` stays in the sets of
`LinearSys.reachRunNear`: over step `j` in `Rti`, at its end in `Rtp`. The stored exponential `e`
is arbitrary, its error is in the sets; `standard` and `wrapping_free` alike.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `X` – start set
* `V` – time-varying input
* `p` – constant input, if any
* `W` – set of the input values
* `x` – trajectory
* `w` – input signal
* `T` – horizon
* `u₀` – value of the constant input
* `η` – Taylor order
* `e` – stored exponential of the step
* `ρ` – zonotope order
* `wf` – whether the algorithm is wrapping-free
* `k` – number of later steps

## Hypotheses
* `traj` – trajectory from the start set
* `hu` – value in the constant input
* `hu0` – value `0` without a constant input
* `hWV` – input values around the constant one
* `hW` – bounded set of input values

## Conclusion
* trajectory in the sets of every step
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike Pointwise Matrix
open NormedSpace (exp)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The sets of `m` later steps. -/
private theorem LinearSys.aux_postRun (sys : LinearSys 𝕋 n) {Δt : 𝕋} (hΔt : 0 < toReal Δt)
    {x₀ u₀ : Vec ℝ n} {V : Set (Vec ℝ n)} (hV : Bornology.IsBounded V) {wf : Bool}
    (e : Mat 𝕋 n n) {E : Interval (Mat 𝕋 n n)}
    (hE : exp (toReal Δt • Scalar.toRealMat sys.A) ∈ E.toSet) (ρ m : ℕ) : -- --- CONCL ---
    ∀ (k : ℕ) (st : LinearSys.ReachStateNear 𝕋 n), sys.IsReachStateNear Δt x₀ u₀ V wf k st →
      ∀ j, ∀ r ∈ (LinearSys.step_postRun e E ρ wf m st)[j]?,
        sys.IsReachStepNear Δt x₀ u₀ V (k + 1 + j) r := by -- --- PROOF ---
  induction m with
  | zero => intro k st _ j r h; simp [LinearSys.step_postRun] at h
  | succ m ih =>
    intro k st hst j r h
    rw [LinearSys.step_postRun] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.mem_def, Option.some.injEq] at h
      subst h
      exact sys.isReachStepNear_post hΔt hV hst e hE ρ
    | succ j =>
      rw [List.getElem?_cons_succ] at h
      have := ih (k + 1) _ (sys.isReachStateNear_post hΔt hV hst e hE ρ) j r h
      rwa [show k + 1 + 1 + j = k + 1 + (j + 1) by omega] at this


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.IsCanonicalTrajectory.reachRunNear_outer {sys : LinearSys 𝕋 n} {Δt : 𝕋}
    {X V : Zonotope (Vec 𝕋 n)} {p : Option (Zonotope (Vec 𝕋 n))} {W : Set (Vec ℝ n)}
    {x w : ℝ → Vec ℝ n} {T : ℝ} (traj : sys.IsCanonicalTrajectory (S := ExactSet) (Set.Icc 0 T)
      X.toSet W x w) {u₀ : Vec ℝ n} (hu : ∀ P ∈ p, u₀ ∈ P.toSet) (hu0 : p = none → u₀ = 0)
    (hWV : ∀ v ∈ W, v - u₀ ∈ V.toSet) (hW : Bornology.IsBounded W) (η : ℕ)
    (e : Mat 𝕋 n n) (ρ : ℕ) (wf : Bool) (k : ℕ) : -- --- CONCL ---
    ∀ L ∈ sys.reachRunNear Δt η e ρ wf X V p k, ∀ (j : ℕ), ∀ r ∈ L[j]?, ∀ t : ℝ,
      j * toReal Δt ≤ t → t ≤ (j + 1 : ℕ) * toReal Δt → t ≤ T →
        x t ∈ r.Rti.toSet ∧ (t = (j + 1 : ℕ) * toReal Δt → x t ∈ r.Rtp.toSet) := by -- --- PROOF ---
  intro L hL j r hr t h0 h1 hT
  rw [Option.mem_def] at hL
  unfold LinearSys.reachRunNear at hL
  simp only [Option.bind_eq_bind, Option.pure_def] at hL
  split at hL
  · simp at hL
  rename_i hc
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hc
  obtain ⟨M, hM, hL⟩ := Option.bind_eq_some_iff.1 hL
  simp only [Option.some.injEq] at hL
  have hVb : Bornology.IsBounded V.toSet := CompactSet.isBounded_toSet V
  obtain ⟨hΔt, -, -, hE, -⟩ := sys.stepMatricesNear_spec M hM
  obtain ⟨hst, hstep⟩ := sys.isReachStateNear_initReach (V := V) hM e ρ wf traj.init hu hu0
  have hj : (0 : ℝ) ≤ j * toReal Δt := mul_nonneg (Nat.cast_nonneg j) hΔt.le
  -- every step holds the flow plus the input's share
  have hall : sys.IsReachStepNear Δt (x 0) u₀ V.toSet j r := by
    subst hL
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.mem_def, Option.some.injEq] at hr
      subst hr; exact hstep
    | succ j =>
      rw [List.getElem?_cons_succ] at hr
      have := sys.aux_postRun hΔt hVb e hE ρ k 0 _ hst j r hr
      rwa [show 0 + 1 + j = j + 1 by omega] at this
  -- the input's share up to `t` lies in the one up to the end of the step
  have hp := traj.sub_mem_inputReach_shift (S := ExactSet) (U := V.toSet) u₀ hWV hW hVb
    ⟨hj.trans h0, hT⟩
  obtain ⟨g1, g2⟩ := hall _ (sys.inputReach_mono (S := ExactSet) (U := V.toSet) hVb
    (Zonotope.zero_mem_of_isCentered hc) (hj.trans h0) h1 hp)
  have ex : sys.affineFlow (x 0) u₀ t + (x t - sys.affineFlow (x 0) u₀ t) = x t := by abel
  refine ⟨?_, fun ht => ?_⟩
  · have := g1 (t - j * toReal Δt) (by linarith) (by push_cast at h1; linarith)
    rw [add_sub_cancel] at this
    exact ex ▸ this
  · rw [← ht] at g2
    exact ex ▸ g2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
