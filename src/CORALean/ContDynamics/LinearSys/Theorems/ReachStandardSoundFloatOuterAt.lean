module

public import CORALean.ContDynamics.LinearSys.Operations.ReachStandardSoundFloat
public import CORALean.ContDynamics.LinearSys.Theorems.StandardReduceFloatSound
public import CORALean.ContDynamics.LinearSys.Theorems.InputReachInputBoxes
public import CORALean.ContDynamics.LinearSys.Theorems.IsVerifyZonoInit
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyBoxOutFloat
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoLevelAnyFloatSound
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoStepFloat

@[expose] public section

/-!
# The sound standard reach encloses every output at the coefficients of its start

[1]'s recurrence in floats. The state after every step encloses the system at its end
(`LinearSys.verifyZonoStepFloat_sound`), and the reduction keeps that, since the box holds the
generators that leave. So the set over a step holds every output over it, and the set at its end
every output there, whatever the order, the certificate and the rounding are. The first generators
of every set are those of the initial set with the same coefficients: it is only the varying input
whose generators are reduced.

## Inputs
* `sys` – linear system, its `A` the system matrix
* `c` – float center of the initial set
* `G` – float generators of the initial set
* `Bm` – float input matrix
* `uc` – float center of the input set
* `GU` – float generators of the input set
* `C` – float output matrix
* `cert` – Lyapunov certificate `(P, L, a, σ)` of `A`, if any
* `speed` – whether the curvature of a step is bounded from the speed `A x + u`
* `Δt` – float step size
* `ρ` – order of the varying input's solution
* `N` – number of steps

## Hypotheses
* none

## Conclusion
* there are `N` pairs of sets, and the sets of the step `j` hold every output over
  `[j Δt, (j + 1) Δt]` and at `(j + 1) Δt`, at the coefficients of its initial state

## References

* [1] [A. Girard. "Reachability of Uncertain Linear Systems Using Zonotopes". Hybrid Systems:
      Computation and Control,
      2005.](../../../../../references/2005/girard-hscc-reachability-zonotopes.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m k p q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The steps from an enclosing state at `t`: one pair of sets per step, holding its outputs. -/
private theorem LinearSys.aux_loop (sys : LinearSys 𝕋 n) {s : Vec 𝕋 n}
    (hs : ∀ i, 0 < toReal (s i)) {u0r : Mat ℝ n 1} {Mr : Mat ℝ n p} (C : Mat 𝕋 q n)
    (c₀ : Vec ℝ n) (G₀ : Mat ℝ n m) (cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)) (count : ℕ)
    {L : LinearSys.VerifyZonoLevel 𝕋 n p}
    (hL : sys.IsVerifyZonoLevel (toRealVec s) u0r Mr true L) : -- --- CONCL ---
    ∀ (N : ℕ) (t : ℝ) (st : LinearSys.VerifyZonoState 𝕋 n m)
      (sets : List (LinearSys.VerifyZono 𝕋 q × LinearSys.VerifyZono 𝕋 q)),
      sys.IsVerifyZonoInvariant (toRealVec s) c₀ G₀ (fun l => u0r l 0)
        ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) t st →
      sys.IsVerifyZonoWeighted cert (toRealVec s) c₀ G₀ (fun l => u0r l 0) t st →
      LinearSys.step_standardLoopFloat s C
        (cert.map fun (P, L, a, σ) => Krylov.lyapunovCertificateFloat sys.A P L a σ) count L N st
          = some sets →
      sets.length = N ∧ ∀ (j : ℕ) (hj : j < sets.length), ∀ b : Fin m → ℝ, (∀ i, |b i| ≤ 1) →
        ∀ τ : ℝ, 0 ≤ τ → τ ≤ toReal L.Δt → ∀ y ∈ sys.inputReach (S := ExactSet)
          ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) (t + j * toReal L.Δt + τ),
          let x := exp ((t + j * toReal L.Δt + τ) • toRealMat sys.A) *ᵥ (c₀ + G₀ *ᵥ b)
            + Real.MatExp.expIntegral (toRealMat sys.A) (t + j * toReal L.Δt + τ)
              *ᵥ (fun l => u0r l 0) + y
          toRealMat C *ᵥ x ∈ sets[j].1.toSetAt (List.ofFn b) ∧
            (τ = toReal L.Δt →
              toRealMat C *ᵥ x ∈ sets[j].2.toSetAt (List.ofFn b)) := by -- --- PROOF ---
  intro N
  induction N with
  | zero =>
    intro t st sets _ _ h
    simp only [LinearSys.step_standardLoopFloat, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun j hj => absurd hj (by simp)⟩
  | succ N ih =>
    intro t st sets hinv hwt h
    simp only [LinearSys.step_standardLoopFloat] at h
    split at h
    · simp at h
    rename_i r hr
    split at h
    rotate_left
    · simp at h
    rename_i Z Y Ye rest hS hrest
    simp only [Option.some.injEq] at h
    subst h
    -- the shared step, the reduction, then the steps after it
    obtain ⟨hinv', hwt', -, hhold⟩ :=
      LinearSys.verifyZonoStepFloat_sound sys hs C hL hinv cert hwt _ r hr
    obtain ⟨hlen, hlater⟩ := ih _ _ _ (sys.standardReduceFloat_sound count hinv') hwt' hrest
    refine ⟨by simp [hlen], fun j hj => ?_⟩
    cases j with
    | zero =>
      intro b hb τ h0 h1 y hy
      simp only [Nat.cast_zero, zero_mul, add_zero] at hy ⊢
      exact hhold Z Y Ye hS b hb τ h0 h1 y hy
    | succ j =>
      have ht : t + ((j + 1 : ℕ) : ℝ) * toReal L.Δt = t + toReal L.Δt + j * toReal L.Δt := by
        push_cast; ring
      rw [ht]
      exact hlater j (by simpa using hj)


-- =======================================  MAIN THEOREM  ======================================= --

/-- The standard reach holds every output of `ẋ = Ax + Bu`, `y = Cx` from `⟨c, G⟩` under inputs
`u(t) ∈ ⟨u_c, G_U⟩`: over the step `j` in its first set, at its end in its second, at `b`. -/
theorem LinearSys.reachStandardSoundFloat_outer_at (sys : LinearSys 𝕋 n) {c : Vec 𝕋 n}
    {G : Mat 𝕋 n m} {Bm : Mat 𝕋 n k} {uc : Vec 𝕋 k} {GU : Mat 𝕋 k p} {C : Mat 𝕋 q n}
    {cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)} {speed : Bool} {Δt : 𝕋}
    {ρ N : ℕ} : -- --- CONCL ---
    ∀ sets ∈ LinearSys.reachStandardSoundFloat sys.A c G Bm uc GU C cert speed Δt ρ N,
      sets.length = N ∧ ∀ (j : ℕ) (hj : j < sets.length), ∀ b : Fin m → ℝ, (∀ i, |b i| ≤ 1) →
        ∀ t ∈ Set.Icc (j * toReal Δt) ((j + 1) * toReal Δt), ∀ y ∈ sys.inputReach (S := ExactSet)
          ((fun β => toRealMat Bm *ᵥ (toRealVec uc + toRealMat GU *ᵥ β)) '' Set.Icc (-1) 1) t,
          let x := exp (t • toRealMat sys.A) *ᵥ (toRealVec c + toRealMat G *ᵥ b) + y
          toRealMat C *ᵥ x ∈ sets[j].1.toSetAt (List.ofFn b) ∧
            (t = (j + 1) * toReal Δt →
              toRealMat C *ᵥ x ∈ sets[j].2.toSetAt (List.ofFn b)) := by -- --- PROOF ---
  intro sets h
  replace h : LinearSys.reachStandardSoundFloat sys.A c G Bm uc GU C cert speed Δt ρ N
    = some sets := h
  -- the input in its boxes, positive scales, the enclosures of the step size
  obtain ⟨u0r, hu, Mr, hM, hsplit⟩ := sys.inputReach_inputBoxes Bm uc GU
  unfold LinearSys.reachStandardSoundFloat at h
  dsimp only at h
  by_cases hsc : (!(List.finRange n).all fun i => ltStrict FloatOps.zero
      ((MatExp.balanceScalesFloat sys.A).sup i)) = true
  · rw [if_pos hsc] at h; simp at h
  rw [if_neg hsc] at h
  have hsc' : ∀ i, ltStrict FloatOps.zero ((MatExp.balanceScalesFloat sys.A).sup i) = true := by
    simpa using hsc
  have hs : ∀ i, 0 < toReal ((MatExp.balanceScalesFloat sys.A).sup i) := fun i => by
    have := toReal_lt_of_ltStrict (hsc' i)
    rwa [toReal_zero] at this
  split at h
  · simp at h
  rename_i L hLv
  obtain ⟨hΔ, hL⟩ := LinearSys.verifyZonoLevelAnyFloat_sound sys hs hu hM Δt true speed L hLv
  -- the start encloses, so every step does
  obtain ⟨hinv0, hwt0⟩ := sys.isVerifyZono_init
      (toRealVec ((MatExp.balanceScalesFloat sys.A).sup)) c G
    (fun l => u0r l 0) ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) cert
  obtain ⟨hlen, hhold⟩ := LinearSys.aux_loop sys hs C (toRealVec c) (toRealMat G) cert _ hL N 0 _
    sets hinv0 hwt0 h
  refine ⟨hlen, fun j hj b hb t ht y hy => ?_⟩
  rw [hΔ] at hhold
  have hΔ0 : 0 < toReal Δt := by rw [← hΔ]; exact hL.1
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
  -- the constant input's part and the varying part
  obtain ⟨y₀, hy₀, rfl⟩ := hsplit t ht0 y hy
  have hτ := hhold j hj b hb (t - j * toReal Δt) (by linarith [ht.1]) (by linarith [ht.2]) y₀
    (by rw [zero_add, add_sub_cancel]; exact hy₀)
  simp only [zero_add, add_sub_cancel] at hτ
  dsimp only
  rw [← add_assoc]
  exact ⟨hτ.1, fun hte => hτ.2 (by rw [hte]; ring)⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
