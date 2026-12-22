module

public import CORALean.ContDynamics.LinearSys.Definitions.IsVerifyZonoLevel
public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoLevelFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpBallFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.VerifyCorrectionInputFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.VerifyCorrectionStateFloat
public import CORALean.ContDynamics.LinearSys.Theorems.ExistsEqTaylorAddOfMemInputReach
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyInputSolutionFloat
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter

@[expose] public section

/-!
# `LinearSys.verifyZonoLevelFloat` encloses what a step needs

Returned enclosures of `Δt` satisfy `LinearSys.IsVerifyZonoLevel`: the ball of `e^{AΔt}` by
`MatExp.norm_scaleConj_exp_sub_le_expBallFloat`, the input's solution by
`LinearSys.verifyInputSolutionFloat_mem` (an input whose box tests zero is zero and contributes
nothing), the two curvatures by the correction matrices' theorems.

## Inputs
* `sys` – linear system
* `s` – float scales
* `u₀` – float box of the constant input
* `MU` – float box of the generators of the input
* `u0r` – constant input
* `Mr` – generators of the input
* `Δt` – float step size
* `full` – whether the correction matrix of the state is computed
* `speed` – whether the curvature is bounded from the speed

## Hypotheses
* `hs` – the scales are positive
* `hu` – the constant input lies in its box
* `hM` – the input's generators lie in their box

## Conclusion
* returned enclosures are those of `Δt` and hold what the step needs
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

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n p : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- What the input's boxes enclose: `T`'s conclusion of `LinearSys.verifyInputSolutionFloat_mem`. -/
private def LinearSys.aux_inputFacts (sys : LinearSys 𝕋 n) (Δt : 𝕋)
    (I : LinearSys.VerifyInputSolution 𝕋 n p) (u0r : Mat ℝ n 1) (Mr : Mat ℝ n p) : Prop :=
  Real.MatExp.expIntegral (toRealMat sys.A) (toReal Δt) * u0r ∈ I.w.toSet ∧
  ∃ X : Fin I.V.length → Mat ℝ n p, (∀ i, X i ∈ (I.V[i.1]).toSet) ∧ (∑ i, X i) ∈ I.Vs.toSet ∧
    (∀ l, ∑ c, |(Real.MatExp.expIntegral (toRealMat sys.A) (toReal Δt) * Mr) l c
      - (∑ i, X i) l c| ≤ toReal (I.ρ l)) ∧
    ∀ z ∈ sys.inputReach (S := ExactSet) ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) (toReal Δt),
      ∃ b : Fin I.V.length → Fin p → ℝ, (∀ i c, |b i c| ≤ 1) ∧ ∃ y : Vec ℝ n,
        (∀ l, |y l| ≤ toReal (I.ρ l)) ∧ z = (∑ i, X i *ᵥ b i) + y

/-- A float that tests zero both ways reads as zero. -/
private theorem LinearSys.aux_isZero {x : 𝕋} (h : (le x FloatOps.zero && le
    FloatOps.zero x) = true) : -- --- CONCL ---
    toReal x = 0 := by -- --- PROOF ---
  obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ ▸ h
  have a := toReal_le_of_le h1
  have b := toReal_le_of_le h2
  rw [toReal_zero] at a b
  linarith

/-- The boxes of a step enclose the input: the input solution's facts and `G u₀`. -/
private theorem LinearSys.aux_inputBoxes_mem (sys : LinearSys 𝕋 n) {s : Vec 𝕋 n}
    (hs : ∀ i, 0 < toReal (s i)) {Δt : 𝕋} (hΔt : 0 < toReal Δt) {u₀ : Interval (Mat 𝕋 n 1)}
    {MU : Interval (Mat 𝕋 n p)} {u0r : Mat ℝ n 1} (hu : u0r ∈ u₀.toSet) {Mr : Mat ℝ n p}
    (hM : Mr ∈ MU.toSet) {I : LinearSys.VerifyInputSolution 𝕋 n p} {g : Interval (Mat 𝕋 n 1)}
    (hbox : LinearSys.step_verifyZonoInputFloat sys.A s Δt u₀ MU = some (I, g)) : -- --- CONCL ---
    LinearSys.aux_inputFacts sys Δt I u0r Mr ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ toReal Δt →
      (Real.MatExp.expIntegral (toRealMat sys.A) τ
        - (τ / toReal Δt) • Real.MatExp.expIntegral (toRealMat sys.A) (toReal Δt)) * u0r
        ∈ g.toSet := by -- --- PROOF ---
  unfold LinearSys.step_verifyZonoInputFloat at hbox
  dsimp only at hbox
  split at hbox
  rotate_left
  · simp at hbox
  rename_i I' g' hI hg
  simp only [Option.some.injEq, Prod.mk.injEq] at hbox
  obtain ⟨rfl, rfl⟩ := hbox
  -- an input whose box tests zero is zero
  have hu0 : (!(List.finRange n).all fun l => (le (u₀.inf l 0) FloatOps.zero
      && le FloatOps.zero (u₀.inf l 0)) && (le (u₀.sup l 0) FloatOps.zero
      && le FloatOps.zero (u₀.sup l 0))) = false → u0r = 0 := by
    intro h
    simp only [Bool.not_eq_false', List.all_eq_true, List.mem_finRange, forall_const,
      Bool.and_eq_true] at h
    funext l c
    have hc : c = 0 := Subsingleton.elim _ _
    subst hc
    obtain ⟨h1, h2⟩ := Interval.mem_mat_iff.mp hu l 0
    have a := LinearSys.aux_isZero (Bool.and_eq_true _ _ ▸ (h l).1)
    have b := LinearSys.aux_isZero (Bool.and_eq_true _ _ ▸ (h l).2)
    simp only [Matrix.zero_apply]
    linarith
  -- likewise the generators of the input
  have hM0 : (!(List.finRange n).all fun l => (List.finRange p).all fun c =>
      (le (MU.inf l c) FloatOps.zero && le FloatOps.zero (MU.inf l c))
      && (le (MU.sup l c) FloatOps.zero && le FloatOps.zero (MU.sup l c))) = false → Mr = 0 := by
    intro h
    simp only [Bool.not_eq_false', List.all_eq_true, List.mem_finRange, forall_const,
      Bool.and_eq_true] at h
    funext l c
    obtain ⟨h1, h2⟩ := Interval.mem_mat_iff.mp hM l c
    have a := LinearSys.aux_isZero (Bool.and_eq_true _ _ ▸ (h l c).1)
    have b := LinearSys.aux_isZero (Bool.and_eq_true _ _ ▸ (h l c).2)
    simp only [Matrix.zero_apply]
    linarith
  -- the input's facts, or the zero input's
  constructor
  · split_ifs at hI with hhas
    · exact LinearSys.verifyInputSolutionFloat_mem sys hs hΔt hu hM I' (Option.mem_def.mpr hI)
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hhas
      have hu' := hu0 hhas.1
      have hM' := hM0 hhas.2
      simp only [Option.some.injEq] at hI
      subst hI hu' hM'
      refine ⟨Interval.mem_mat_iff.mpr fun l c => ?_, fun i => i.elim0, fun i => i.elim0,
        Interval.mem_mat_iff.mpr fun l c => ?_, fun l => ?_, ?_⟩
      · simp [Interval.point, toReal_zero]
      · simp [Interval.point, toReal_zero]
      · simp [toReal_zero]
      -- the zero input contributes the remainder only
      intro z hz
      obtain ⟨b, -, y, hy, hzeq⟩ :=
        sys.exists_eq_taylor_add_of_mem_inputReach (0 : Mat ℝ n p) hΔt 0 hz
      refine ⟨fun i => i.elim0, fun i => i.elim0, y, fun l => ?_, ?_⟩
      · have h := hy l
        simp only [Matrix.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero] at h
        simp only [toReal_zero]; exact h
      · rw [hzeq]; simp
    -- `G u₀`, or nothing without a constant input
  · intro τ hτ0 hτ1
    split_ifs at hg with hhas
    · obtain ⟨⟨η, Gm⟩, hGm, rfl⟩ := Option.map_eq_some_iff.mp hg
      simp only [Interval.materialiseMat_eq]
      exact Interval.matMul_outer _ _ (MatExp.expIntegralDiff_mem_verifyCorrectionInputFloat
        sys.A hs hΔt (η, Gm) (Option.mem_def.mpr hGm) τ hτ0 hτ1) hu
    · simp only [Bool.not_eq_true] at hhas
      rw [hu0 hhas]
      simp only [Option.some.injEq] at hg
      subst hg
      exact Interval.mem_mat_iff.mpr fun l c => by simp [Interval.point, toReal_zero]


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.verifyZonoLevelFloat_sound (sys : LinearSys 𝕋 n) {s : Vec 𝕋 n}
    (hs : ∀ i, 0 < toReal (s i)) {u₀ : Interval (Mat 𝕋 n 1)} {MU : Interval (Mat 𝕋 n p)}
    {u0r : Mat ℝ n 1} (hu : u0r ∈ u₀.toSet) {Mr : Mat ℝ n p} (hM : Mr ∈ MU.toSet) (Δt : 𝕋)
    (full speed : Bool) : -- --- CONCL ---
    ∀ L ∈ LinearSys.verifyZonoLevelFloat sys.A s u₀ MU Δt full speed,
      L.Δt = Δt ∧ sys.IsVerifyZonoLevel (toRealVec s) u0r Mr full L := by -- --- PROOF ---
  intro L h
  replace h : LinearSys.verifyZonoLevelFloat sys.A s u₀ MU Δt full speed = some L := h
  unfold LinearSys.verifyZonoLevelFloat at h
  -- a positive step size
  have hpos : ltStrict (FloatOps.zero : 𝕋) Δt = true := by
    by_contra hc
    rw [if_pos (by simpa using hc)] at h
    simp at h
  rw [if_neg (by simpa using hpos)] at h
  have hΔt : 0 < toReal Δt := by
    have := toReal_lt_of_ltStrict hpos
    rwa [toReal_zero] at this
  -- the ball, the input's boxes, the correction matrix
  split at h
  · simp at h
  rename_i D r hDr
  split at h
  · simp at h
  rename_i I gu hIg
  split at h
  · simp at h
  rename_i F hF
  obtain ⟨⟨hw, X, hX, -, -, hz⟩, hgu⟩ := LinearSys.aux_inputBoxes_mem sys hs hΔt hu hM hIg
  -- the level is the parts, with the input's correction matrix where the speed is asked for
  have hL : ∃ S : Option (LinearSys.VerifyZonoSpeed 𝕋 n), L = ⟨Δt, D, r, I, gu, F, S⟩ ∧
      ∀ S' ∈ S, ∃ G ∈ MatExp.verifyCorrectionInputFloat sys.A s Δt, S' = ⟨sys.A, u₀, G.2⟩ := by
    split_ifs at h with hsp
    · exact ⟨none, (Option.some.inj h).symm, fun S' hS' => by simp at hS'⟩
    split at h
    · simp at h
    rename_i G hG
    exact ⟨_, (Option.some.inj h).symm, fun S' hS' => ⟨G, hG, (Option.some.inj hS').symm⟩⟩
  obtain ⟨S, rfl, hS⟩ := hL
  refine ⟨rfl, hΔt, MatExp.norm_scaleConj_exp_sub_le_expBallFloat sys.A hs hΔt.le (D, r)
    (Option.mem_def.mpr hDr), ⟨hw, X, hX, hz⟩, hgu, fun hfull τ hτ0 hτ1 => ?_,
    fun S' hS' => ?_⟩
  rotate_left
  -- the speed's parts: the system, the input's box and `[G]`
  · obtain ⟨G, hG, rfl⟩ := hS S' hS'
    exact ⟨rfl, hu, fun τ hτ0 hτ1 =>
      MatExp.expIntegralDiff_mem_verifyCorrectionInputFloat sys.A hs hΔt G hG τ hτ0 hτ1⟩
  rw [if_pos hfull] at hF
  obtain ⟨⟨η, F'⟩, hF', rfl⟩ := Option.map_eq_some_iff.mp hF
  exact MatExp.expDiff_mem_verifyCorrectionStateFloat sys.A hs hΔt (η, F')
    (Option.mem_def.mpr hF') τ hτ0 hτ1

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
