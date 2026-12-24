module

public import CORALean.ContDynamics.LinearSys.Operations.ReachAdaptiveSoundFloat
public import CORALean.ContDynamics.LinearSys.Theorems.InputReachInputBoxes
public import CORALean.ContDynamics.LinearSys.Theorems.IsVerifyZonoInit
public import CORALean.ContDynamics.LinearSys.Theorems.ReachAdaptiveSoundFloatTable
public import CORALean.ContDynamics.LinearSys.Theorems.ReachAdaptiveSoundFloatTrial
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoLevelFloat
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoStepFloat
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoToSetAtAppend

@[expose] public section

/-!
# The sound adaptive reach encloses every output of the system

[1, Alg. 2] in floats, whatever its tuning chooses. A step of level `i` covers `2^(N-i)` cells of
the grid `T j / 2^N` and has the size `T / 2^i` exactly, so the times of the steps are exact and
the steps cover `[0, T]`. The state after every step encloses the system at its end
(`LinearSys.verifyZonoStepFloat_sound`), so the set over a step holds every output over it and the
set at its end every output there. The errors, budgets and levels are read by no proof.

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
* `T` – horizon
* `emax` – bound on the error of every set
* `N` – finest level
* `skip` – stretches of cells where no set is needed
* `fuel` – largest number of trials

## Hypotheses
* none

## Conclusion
* the steps cover `[0, T]`; a step without sets lies in a skipped stretch; any other step's sets
  hold every output over it and at its end

## References

* [1] [M. Wetzlinger, N. Kochdumper, S. Bak and M. Althoff. "Fully-Automated Verification of Linear
      Systems Using Inner- and Outer-Approximations of Reachable Sets". IEEE Transactions on
      Automatic Control,
      2023.](../../../../../references/2023/wetzlinger-fully-automated-verification.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m k p q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- What a step promises of its size, of a step without sets, and of its sets. -/
private def LinearSys.aux_stepOk (sys : LinearSys 𝕋 n) (c₀ : Vec ℝ n) (G₀ : Mat ℝ n m)
    (u0v : Vec ℝ n) (V : Set (Vec ℝ n)) (C : Mat 𝕋 q n) (T : ℝ) (N : ℕ) (skip : List (ℕ × ℕ))
    (r : LinearSys.AdaptiveSoundStep 𝕋 q) : Prop :=
  0 ≤ T * r.start / 2 ^ N ∧ toReal r.Δt = T * r.width / 2 ^ N ∧ 0 < toReal r.Δt ∧
  (r.sets = none → ∃ ab ∈ skip, ab.1 ≤ r.start ∧ r.start + r.width ≤ ab.2) ∧
  ∀ Y Ye, r.sets = some (Y, Ye) → ∀ b : Fin m → ℝ, (∀ j, |b j| ≤ 1) →
    ∀ τ : ℝ, 0 ≤ τ → τ ≤ toReal r.Δt → ∀ y ∈ sys.inputReach (S := ExactSet) V
      (T * r.start / 2 ^ N + τ),
      let x := exp ((T * r.start / 2 ^ N + τ) • toRealMat sys.A) *ᵥ (c₀ + G₀ *ᵥ b)
        + Real.MatExp.expIntegral (toRealMat sys.A) (T * r.start / 2 ^ N + τ) *ᵥ u0v + y
      toRealMat C *ᵥ x ∈ Y.toSet ∧ (τ = toReal r.Δt → toRealMat C *ᵥ x ∈ Ye.toSet)

/-- The trials from an enclosing state at the cell `j`: the steps after `out` keep their promises
and cover the cells from `j` on. -/
private theorem LinearSys.aux_trials (sys : LinearSys 𝕋 n) {s : Vec 𝕋 n}
    (hs : ∀ i, 0 < toReal (s i)) {u0r : Mat ℝ n 1} {Mr : Mat ℝ n p} (C : Mat 𝕋 q n)
    (c₀ : Vec ℝ n) (G₀ : Mat ℝ n m) (cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋))
    {emax red bmax T : 𝕋} {N : ℕ} {skip : List (ℕ × ℕ)}
    {level : ℕ → Option (LinearSys.VerifyZonoLevel 𝕋 n p)}
    (hlev : ∀ i L, level i = some L → i ≤ N ∧ L.Δt = halfPow i T ∧
      sys.IsVerifyZonoLevel (toRealVec s) u0r Mr true L) : -- --- CONCL ---
    ∀ (fuel j i : ℕ) (share : 𝕋) (st : LinearSys.VerifyZonoState 𝕋 n m) (kept : 𝕋)
      (out steps : List (LinearSys.AdaptiveSoundStep 𝕋 q)),
      sys.IsVerifyZonoInvariant (toRealVec s) c₀ G₀ (fun l => u0r l 0)
        ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) (toReal T * j / 2 ^ N) st →
      sys.IsVerifyZonoWeighted cert (toRealVec s) c₀ G₀ (fun l => u0r l 0)
        (toReal T * j / 2 ^ N) st →
      LinearSys.step_adaptiveTrials s C
        (cert.map fun (P, L, a, σ) => Krylov.lyapunovCertificateFloat sys.A P L a σ) emax red bmax N
        skip level fuel j i share st kept out = some steps →
      ∃ new, steps = out.reverse ++ new ∧
        (2 ^ N ≤ j ∨ ∀ t ∈ Set.Icc (toReal T * j / 2 ^ N) (toReal T), ∃ r ∈ new,
          toReal T * r.start / 2 ^ N ≤ t ∧ t ≤ toReal T * (r.start + r.width) / 2 ^ N) ∧
        ∀ r ∈ new, sys.aux_stepOk c₀ G₀ (fun l => u0r l 0) ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1)
          C (toReal T) N skip r := by -- --- PROOF ---
  intro fuel
  induction fuel with
  | zero =>
    intro j i share st kept out steps _ _ h
    simp only [LinearSys.step_adaptiveTrials] at h
    split_ifs at h with hj
    simp only [Option.some.injEq] at h
    exact ⟨[], by simp [h], Or.inl hj, by simp⟩
  | succ fuel ih =>
    intro j i share st kept out steps hinv hwt h
    simp only [LinearSys.step_adaptiveTrials] at h
    by_cases hj : 2 ^ N ≤ j
    · rw [if_pos hj, Option.some.injEq] at h
      exact ⟨[], by simp [h], Or.inl hj, by simp⟩
    rw [if_neg hj] at h
    split at h
    rotate_left
    · -- a refused trial: the same cell, one level finer
      split_ifs at h with hi
      exact ih j (i + 1) share st kept out steps hinv hwt h
    rename_i r st' kept' room htrial
    -- the trial is the proved step at the level `i`
    obtain ⟨L, hL, htr⟩ := Option.bind_eq_some_iff.mp htrial
    obtain ⟨hiN, hΔ, hLs⟩ := hlev i L hL
    set full := LinearSys.step_adaptiveFull skip j (2 ^ (N - i)) with hfull
    obtain ⟨z, hz, hst, hstart, hwidth, hrΔ, -, hsets⟩ :=
      LinearSys.exists_mem_verifyZonoStepFloat_of_adaptiveTrial _ htr
    dsimp only at hst hstart hwidth hrΔ hsets
    subst hst
    have hLf : sys.IsVerifyZonoLevel (toRealVec s) u0r Mr full L :=
      ⟨hLs.1, hLs.2.1, hLs.2.2.1, hLs.2.2.2.1, fun _ => hLs.2.2.2.2.1 rfl,
        hLs.2.2.2.2.2⟩
    obtain ⟨hinv', hwt', hsome, hhold⟩ :=
      LinearSys.verifyZonoStepFloat_sound sys hs C hLf hinv cert hwt _ z hz
    -- its size is that of its cells
    have hsize : toReal L.Δt = toReal T * (2 ^ (N - i) : ℕ) / 2 ^ N := by
      rw [hΔ, toReal_halfPow]
      push_cast
      rw [← Nat.sub_add_cancel hiN, pow_add]
      field_simp
      simp
    have hend : toReal T * j / 2 ^ N + toReal L.Δt
        = toReal T * ((j + 2 ^ (N - i) : ℕ) : ℝ) / 2 ^ N := by
      rw [hsize]; push_cast; ring
    rw [hend] at hinv' hwt'
    -- the later steps, then this one
    obtain ⟨new, rfl, hcov, hok⟩ := ih _ _ _ _ _ _ _ hinv' hwt' h
    refine ⟨r :: new, by simp, Or.inr fun t ht => ?_, fun r' hr' => ?_⟩
    · -- over this step's cells, or later
      by_cases hle : t ≤ toReal T * ((j + 2 ^ (N - i) : ℕ) : ℝ) / 2 ^ N
      · refine ⟨r, List.mem_cons_self .., by rw [hstart]; exact ht.1, ?_⟩
        rw [hstart, hwidth]; push_cast at hle ⊢; exact hle
      · rcases hcov with hc | hc
        · -- the grid ends with this step
          exfalso
          apply hle
          refine le_trans ht.2 ?_
          have hT : 0 ≤ toReal T := by
            have h1 := hLs.1
            rw [hΔ, toReal_halfPow] at h1
            exact (pos_of_mul_pos_left (by rwa [div_eq_mul_inv] at h1) (by positivity)).le
          rw [le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hT
        · obtain ⟨r', hr', hmem⟩ := hc t ⟨(not_le.mp hle).le, ht.2⟩
          exact ⟨r', List.mem_cons_of_mem _ hr', hmem⟩
    · rcases List.mem_cons.mp hr' with rfl | hr'
      rotate_left
      · exact hok r' hr'
      refine ⟨by rw [hstart]; exact hinv.1, by rw [hrΔ, hwidth]; exact hsize,
        by rw [hrΔ]; exact hLs.1, fun hnone => ?_, fun Y Ye hY b hb τ h0 h1 y hy => ?_⟩
      · -- no sets: the cells are skipped
        rw [hnone] at hsets
        have hzn : z.sets = none := by
          cases hzs : z.sets with
          | none => rfl
          | some S => rw [hzs] at hsets; simp at hsets
        rw [hzn] at hsome
        have hany : full = false := by simpa using hsome.symm
        rw [hfull, LinearSys.step_adaptiveFull, Bool.not_eq_false', List.any_eq_true] at hany
        obtain ⟨ab, hab, hin⟩ := hany
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
        exact ⟨ab, hab, by rw [hstart]; exact hin.1, by rw [hstart, hwidth]; exact hin.2⟩
      · rw [hsets] at hY
        obtain ⟨⟨Z, Y', Ye'⟩, hS, hYe⟩ := Option.map_eq_some_iff.mp hY
        simp only [Prod.mk.injEq] at hYe
        obtain ⟨rfl, rfl⟩ := hYe
        rw [hstart] at hy ⊢
        rw [hrΔ] at h1 ⊢
        -- the sets at the coefficients `b` lie in the sets
        obtain ⟨h2, h3⟩ := hhold Z Y' Ye' hS b hb τ h0 h1 y hy
        have hbl : ∀ β ∈ List.ofFn b, |β| ≤ 1 := by simpa [List.mem_ofFn] using hb
        exact ⟨LinearSys.VerifyZono.toSetAt_append_subset _ [] hbl h2,
          fun hτ => LinearSys.VerifyZono.toSetAt_append_subset _ [] hbl (h3 hτ)⟩


-- =======================================  MAIN THEOREM  ======================================= --

/-- The adaptive reach holds every output of `ẋ = Ax + Bu`, `y = Cx` from `⟨c, G⟩` under inputs
`u(t) ∈ ⟨u_c, G_U⟩`: its steps cover `[0, T]`, and at every time of a step the output lies in the
set over the step, at the end of the step in the set there; only skipped steps have no sets. -/
theorem LinearSys.reachAdaptiveSoundFloat_outer (sys : LinearSys 𝕋 n) {c : Vec 𝕋 n}
    {G : Mat 𝕋 n m} {Bm : Mat 𝕋 n k} {uc : Vec 𝕋 k} {GU : Mat 𝕋 k p} {C : Mat 𝕋 q n}
    {cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)} {speed : Bool} {T emax : 𝕋} {N : ℕ}
    {skip : List (ℕ × ℕ)}
    {fuel : ℕ} : -- --- CONCL ---
    let time := fun j : ℕ => toReal T * j / 2 ^ N
    ∀ steps ∈ LinearSys.reachAdaptiveSoundFloat sys.A c G Bm uc GU C cert speed T emax N skip fuel,
      (∀ t ∈ Set.Icc 0 (toReal T), ∃ r ∈ steps,
        t ∈ Set.Icc (time r.start) (time (r.start + r.width))) ∧
      ∀ r ∈ steps, toReal r.Δt = time (r.start + r.width) - time r.start ∧
        (r.sets = none → ∃ ab ∈ skip, ab.1 ≤ r.start ∧ r.start + r.width ≤ ab.2) ∧
        ∀ Y Ye, r.sets = some (Y, Ye) → ∀ b : Fin m → ℝ, (∀ j, |b j| ≤ 1) →
          ∀ t ∈ Set.Icc (time r.start) (time (r.start + r.width)),
          ∀ y ∈ sys.inputReach (S := ExactSet)
            ((fun β => toRealMat Bm *ᵥ (toRealVec uc + toRealMat GU *ᵥ β)) '' Set.Icc (-1) 1) t,
            let x := exp (t • toRealMat sys.A) *ᵥ (toRealVec c + toRealMat G *ᵥ b) + y
            toRealMat C *ᵥ x ∈ Y.toSet ∧
              (t = time (r.start + r.width) → toRealMat C *ᵥ x ∈ Ye.toSet) := by -- --- PROOF ---
  intro time steps h
  replace h : LinearSys.reachAdaptiveSoundFloat sys.A c G Bm uc GU C cert speed T emax N skip fuel
    = some steps := h
  -- the input in its boxes, positive scales, the table of levels
  obtain ⟨u0r, hu, Mr, hM, hsplit⟩ := sys.inputReach_inputBoxes Bm uc GU
  unfold LinearSys.reachAdaptiveSoundFloat at h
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
  -- the start encloses, so the trials keep their promises
  obtain ⟨hinv0, hwt0⟩ := sys.isVerifyZono_init
      (toRealVec ((MatExp.balanceScalesFloat sys.A).sup)) c G
    (fun l => u0r l 0) ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) cert
  have h0 : toReal T * ((0 : ℕ) : ℝ) / 2 ^ N = 0 := by simp
  obtain ⟨new, hnew, hcov, hok⟩ := LinearSys.aux_trials sys hs C (toRealVec c) (toRealMat G) cert
    (fun i L hL => by
      obtain ⟨hi, hL⟩ := LinearSys.adaptiveTable_eq_some hL
      exact ⟨hi, LinearSys.verifyZonoLevelFloat_sound sys hs hu hM (halfPow i T) true speed L hL⟩)
    fuel 0 _ _ _ _ [] steps (by rw [h0]; exact hinv0) (by rw [h0]; exact hwt0) h
  simp only [List.reverse_nil, List.nil_append] at hnew
  subst hnew
  -- the cells from 0 on cover the horizon; a step's sets hold the split input
  refine ⟨fun t ht => ?_, fun r hr => ?_⟩
  · rcases hcov with hc | hc
    · exact absurd hc (by simp)
    · obtain ⟨r, hr, h1, h2⟩ := hc t ⟨by rw [h0]; exact ht.1, ht.2⟩
      exact ⟨r, hr, h1, by simp only [time]; push_cast; exact h2⟩
  · obtain ⟨hpos, hsize, -, hnone, hhold⟩ := hok r hr
    have htime : time (r.start + r.width) = time r.start + toReal r.Δt := by
      simp only [time]; rw [hsize]; push_cast; ring
    refine ⟨by rw [htime]; ring, hnone, fun Y Ye hY b hb t ht y hy => ?_⟩
    -- the constant input's part and the varying part
    have ht0 : 0 ≤ t := le_trans hpos ht.1
    obtain ⟨y₀, hy₀, rfl⟩ := hsplit t ht0 y hy
    have hτ := hhold Y Ye hY b hb (t - time r.start) (by linarith [ht.1])
      (by linarith [ht.2]) y₀ (by simp only [time]; rw [add_sub_cancel]; exact hy₀)
    simp only [time, add_sub_cancel] at hτ
    dsimp only
    rw [← add_assoc]
    exact ⟨hτ.1, fun hte => hτ.2 (by rw [hte, htime]; simp only [time]; ring)⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
