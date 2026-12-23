module

public import CORALean.ContDynamics.LinearSys.Definitions.IsSubstepNode
public import CORALean.ContDynamics.LinearSys.Operations.SubstepNodesFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.AbsSubSupLeWidth
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.Basic
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpBallFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.NormScaleConjLeScaledNormUpFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ScaleConjMul
public import CORALean.ContDynamics.LinearSys.Theorems.ExpIntegralAddMulVec
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint

@[expose] public section

/-!
# The matrices at the substeps hold `e^{At}` and its integral

`LinearSys.substepNodesFloat` returns `2ⁱ` nodes, the one at the place `j` for the time `j h`, and
the node of `2ⁱ h`, `h = Δt / 2ᵏ`. By induction over the doublings: a product and a sum of matrices
with radii hold the product and the sum, and `e^{A(t+τ)} = e^{At} e^{Aτ}`,
`∫₀^{t+τ} e^{As} ds = e^{Aτ} ∫₀ᵗ e^{As} ds + ∫₀^τ e^{As} ds`.

## Inputs
* `A` – float system matrix
* `s` – float scales
* `Δt` – float step size
* `k` – number of halvings
* `E` – `e^{Ah}` with its radius
* `Γ` – `∫₀ʰ e^{As} ds` with its radius

## Hypotheses
* `hs` – the scales are positive
* `hΔt` – the step size is positive
* `hE` – `E` holds `e^{Ah}`
* `hΓ` – `Γ` holds the integral

## Conclusion
* for `i ≤ k` doublings, the returned nodes are those of the times `j h` and `2ⁱ h`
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

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A box around `X` as its upper end and the balanced norm of its width. -/
private theorem LinearSys.aux_width {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i))
    {Q : Interval (Mat 𝕋 n n)} {X : Mat ℝ n n} (hX : X ∈ Q.toSet) :
    ‖Real.MatExp.scaleConj (toRealVec s) (X - toRealMat Q.sup)‖
      ≤ toReal (MatExp.scaledNormUpFloat s fun j l => subUp (Q.sup j l) (Q.inf j l)) :=
  MatExp.norm_scaleConj_le_scaledNormUpFloat hs _ (MatExp.abs_sub_sup_le_width hX)

/-- The product of two matrices with radii holds the product. -/
private theorem LinearSys.aux_ballMul {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i)) {X Y : Mat ℝ n n}
    {X' Y' : Mat 𝕋 n n × 𝕋}
    (hX : ‖Real.MatExp.scaleConj (toRealVec s) (X - toRealMat X'.1)‖ ≤ toReal X'.2)
    (hY : ‖Real.MatExp.scaleConj (toRealVec s) (Y - toRealMat Y'.1)‖
      ≤ toReal Y'.2) : -- --- CONCL ---
    ‖Real.MatExp.scaleConj (toRealVec s) (X * Y - toRealMat (LinearSys.step_ballMul s X' Y').1)‖
      ≤ toReal (LinearSys.step_ballMul s X' Y').2 := by -- --- PROOF ---
  have hs0 : ∀ i, toRealVec s i ≠ 0 := fun i => (hs i).ne'
  set P := toRealMat X'.1 with hP
  set R := toRealMat Y'.1 with hR
  set Q := (Interval.matMul (Interval.point X'.1) (Interval.point Y'.1)).materialiseMat with hQ
  have hPR : P * R ∈ Q.toSet := by
    rw [hQ, Interval.materialiseMat_eq]
    exact Interval.matMul_outer _ _ (Interval.mem_point X'.1) (Interval.mem_point Y'.1)
  have hw := LinearSys.aux_width hs hPR
  -- the balanced norms of the two centers
  have hp := MatExp.norm_scaleConj_le_scaledNormUpFloat hs X'.1 (X := P) fun _ _ => le_rfl
  have hr := MatExp.norm_scaleConj_le_scaledNormUpFloat hs Y'.1 (X := R) fun _ _ => le_rfl
  have hq0 : 0 ≤ toReal Y'.2 := (norm_nonneg _).trans hY
  have hr0 : 0 ≤ toReal X'.2 := (norm_nonneg _).trans hX
  have hXn : ‖Real.MatExp.scaleConj (toRealVec s) X‖
      ≤ toReal (MatExp.scaledNormUpFloat s X'.1) + toReal X'.2 := by
    have h : X = P + (X - P) := by abel
    rw [h, Real.MatExp.scaleConj_add]
    exact (norm_add_le _ _).trans (add_le_add hp hX)
  -- `X Y - Q = X (Y - R) + (X - P) R + (P R - Q)`
  have hsplit : X * Y - toRealMat Q.sup
      = X * (Y - R) + (X - P) * R + (P * R - toRealMat Q.sup) := by noncomm_ring
  show ‖Real.MatExp.scaleConj (toRealVec s) (X * Y - toRealMat Q.sup)‖ ≤ _
  rw [hsplit, Real.MatExp.scaleConj_add, Real.MatExp.scaleConj_add,
    Real.MatExp.scaleConj_mul hs0, Real.MatExp.scaleConj_mul hs0]
  have h1 := (norm_mul_le _ _).trans (mul_le_mul hXn hY (norm_nonneg _)
    ((norm_nonneg _).trans hXn))
  have h2 := (norm_mul_le _ _).trans (mul_le_mul hX hr (norm_nonneg _) hr0)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) hw).trans
    ?_)
  -- the float radius, each operation rounded up
  refine le_trans (add_le_add (add_le_add ?_ (mul_le_mulUp _ _)) le_rfl)
    ((add_le_add (add_le_addUp _ _) le_rfl).trans (add_le_addUp _ _))
  exact (mul_le_mul_of_nonneg_right (add_le_addUp _ _) hq0).trans (mul_le_mulUp _ _)

/-- The sum of two matrices with radii holds the sum. -/
private theorem LinearSys.aux_ballAdd {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i)) {X Y : Mat ℝ n n}
    {X' Y' : Mat 𝕋 n n × 𝕋}
    (hX : ‖Real.MatExp.scaleConj (toRealVec s) (X - toRealMat X'.1)‖ ≤ toReal X'.2)
    (hY : ‖Real.MatExp.scaleConj (toRealVec s) (Y - toRealMat Y'.1)‖
      ≤ toReal Y'.2) : -- --- CONCL ---
    ‖Real.MatExp.scaleConj (toRealVec s) (X + Y - toRealMat (LinearSys.step_ballAdd s X' Y').1)‖
      ≤ toReal (LinearSys.step_ballAdd s X' Y').2 := by -- --- PROOF ---
  set P := toRealMat X'.1 with hP
  set R := toRealMat Y'.1 with hR
  set Q := (Interval.matPlus (Interval.point X'.1) (Interval.point Y'.1)).materialiseMat with hQ
  have hPR : P + R ∈ Q.toSet := by
    rw [hQ, Interval.materialiseMat_eq]
    exact Interval.matPlus_outer _ _ (Interval.mem_point X'.1) (Interval.mem_point Y'.1)
  have hsplit : X + Y - toRealMat Q.sup = (X - P) + (Y - R) + (P + R - toRealMat Q.sup) := by abel
  show ‖Real.MatExp.scaleConj (toRealVec s) (X + Y - toRealMat Q.sup)‖ ≤ _
  rw [hsplit, Real.MatExp.scaleConj_add, Real.MatExp.scaleConj_add]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hX hY))
    (LinearSys.aux_width hs hPR)).trans ((add_le_add (add_le_addUp _ _) le_rfl).trans
      (add_le_addUp _ _)))

/-- `∫₀^{t+τ} e^{As} ds = ∫₀^τ e^{As} ds + e^{Aτ} ∫₀ᵗ e^{As} ds`, as matrices. -/
private theorem LinearSys.aux_expIntegral_add (A : Mat ℝ n n) {t τ : ℝ} (ht : 0 ≤ t)
    (hτ : 0 ≤ τ) : -- --- CONCL ---
    Real.MatExp.expIntegral A (t + τ)
      = Real.MatExp.expIntegral A τ + exp (τ • A)
        * Real.MatExp.expIntegral A t := by -- --- PROOF ---
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [Real.MatExp.expIntegral_add_mulVec A _ ht hτ, Matrix.add_mulVec, Matrix.mulVec_mulVec,
    add_comm]

/-- The node at `t + τ` from those at `t` and `τ`. -/
private theorem LinearSys.aux_shift {A : Mat ℝ n n} {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i))
    {Δt t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) {Nt Nτ : LinearSys.SubstepNode 𝕋 n}
    (h : LinearSys.IsSubstepNode A (toRealVec s) Δt t Nt)
    (h' : LinearSys.IsSubstepNode A (toRealVec s) Δt τ Nτ) : -- --- CONCL ---
    LinearSys.IsSubstepNode A (toRealVec s) Δt (t + τ)
      (LinearSys.step_substepShift s Nτ Nt) := by -- --- PROOF ---
  obtain ⟨hE, hΓ, h1, h2⟩ := h
  obtain ⟨hE', hΓ', h1', h2'⟩ := h'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t).smul_right τ)]
    exact LinearSys.aux_ballMul hs hE hE'
  · rw [LinearSys.aux_expIntegral_add A ht hτ]
    exact LinearSys.aux_ballAdd hs hΓ' (LinearSys.aux_ballMul hs hE' hΓ)
  · rw [add_div]; exact (addDown_le_add Nt.θ.1 Nτ.θ.1).trans (add_le_add h1 h1')
  · rw [add_div]; exact (add_le_add h2 h2').trans (add_le_addUp Nt.θ.2 Nτ.θ.2)


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.substepNodesFloat_sound (A : Mat 𝕋 n n) {s : Vec 𝕋 n}
    (hs : ∀ i, 0 < toReal (s i)) {Δt : 𝕋} (hΔt : 0 < toReal Δt) {k : ℕ} {E Γ : Mat 𝕋 n n × 𝕋}
    (hE : ‖Real.MatExp.scaleConj (toRealVec s) (exp ((toReal Δt / 2 ^ k) • toRealMat A)
      - toRealMat E.1)‖ ≤ toReal E.2)
    (hΓ : ‖Real.MatExp.scaleConj (toRealVec s) (Real.MatExp.expIntegral (toRealMat A)
      (toReal Δt / 2 ^ k) - toRealMat Γ.1)‖ ≤ toReal Γ.2) : -- --- CONCL ---
    ∀ i ≤ k, ∀ T ∈ LinearSys.substepNodesFloat A s Δt k E Γ i,
      T.1.length = 2 ^ i ∧
        (∀ (j : ℕ) (hj : j < T.1.length), LinearSys.IsSubstepNode (toRealMat A) (toRealVec s)
          (toReal Δt) (j * (toReal Δt / 2 ^ k)) T.1[j]) ∧
        LinearSys.IsSubstepNode (toRealMat A) (toRealVec s) (toReal Δt)
          (2 ^ i * (toReal Δt / 2 ^ k)) T.2 := by -- --- PROOF ---
  have hh : 0 ≤ toReal Δt / 2 ^ k := by positivity
  intro i
  induction i with
  | zero =>
    -- the nodes `0` and `h`
    intro _ T hT
    replace hT := Option.some.inj (Option.mem_def.mp hT)
    subst hT
    have h1 : toRealMat (fun i j : Fin n => if i = j then (one : 𝕋) else FloatOps.zero) = 1 := by
      funext i j
      simp only [toRealMat, Matrix.one_apply]
      split_ifs <;> simp [toReal_one, toReal_zero]
    have h0 : toRealMat (fun _ _ : Fin n => (FloatOps.zero : 𝕋)) = 0 := by
      funext i j; simp [toRealMat, toReal_zero]
    have hI0 : Real.MatExp.expIntegral (toRealMat A) 0 = 0 := by simp [Real.MatExp.expIntegral]
    -- the identity at `0`, the given matrices at `h`
    refine ⟨by simp, fun j hj => ?_, ?_⟩
    · have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      simp only [Nat.cast_zero, zero_mul, List.getElem_cons_zero, LinearSys.IsSubstepNode,
        zero_smul, exp_zero, h1, h0, hI0, sub_self, zero_div, toReal_zero]
      simp [Real.MatExp.scaleConj]
    · have hθ : toReal Δt / 2 ^ k / toReal Δt = toReal (halfPow k (one : 𝕋)) := by
        rw [toReal_halfPow, toReal_one]; field_simp
      rw [pow_zero, one_mul]
      exact ⟨hE, hΓ, le_of_eq hθ.symm, le_of_eq hθ⟩
  | succ i ih =>
    intro hi T hT
    -- the nodes so far and the exponential at the new end
    replace hT := Option.mem_def.mp hT
    rw [LinearSys.substepNodesFloat] at hT
    obtain ⟨⟨T₀, τ⟩, hT₀, hT⟩ := Option.bind_eq_some_iff.mp hT
    obtain ⟨E', hE', hT⟩ := Option.bind_eq_some_iff.mp hT
    replace hT := Option.some.inj hT
    subst hT
    obtain ⟨hlen, hnode, hτ⟩ := ih (by omega) (T₀, τ) hT₀
    have hτ0 : 0 ≤ (2 : ℝ) ^ i * (toReal Δt / 2 ^ k) := by positivity
    refine ⟨by simp [hlen, pow_succ, mul_two], fun j hj => ?_, ?_⟩
    · -- the first half is there, the second is the first shifted
      rcases lt_or_ge j T₀.length with h | h
      · simpa only [List.getElem_append_left h] using hnode j h
      · simp only [List.getElem_append_right h, List.getElem_map]
        have hj' : j - T₀.length < T₀.length := by
          simp only [List.length_append, List.length_map] at hj; omega
        have := LinearSys.aux_shift hs (by positivity) hτ0 (hnode _ hj') hτ
        have hcast : ((j - T₀.length : ℕ) : ℝ) + 2 ^ i = j := by
          rw [Nat.cast_sub h, hlen]; push_cast; ring
        rwa [← add_mul, hcast] at this
    · -- the new end: the exponential by its own enclosure
      have h2 : (2 : ℝ) ^ i * (toReal Δt / 2 ^ k) + 2 ^ i * (toReal Δt / 2 ^ k)
          = 2 ^ (i + 1) * (toReal Δt / 2 ^ k) := by ring
      have := LinearSys.aux_shift hs hτ0 hτ0 hτ hτ
      rw [h2] at this
      refine ⟨?_, this.2⟩
      have hsz : toReal (halfPow (k - (i + 1)) Δt) = 2 ^ (i + 1) * (toReal Δt / 2 ^ k) := by
        rw [toReal_halfPow]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [show i + 1 + m - (i + 1) = m by omega, pow_add]
        field_simp
        ring
      have hb := MatExp.norm_scaleConj_exp_sub_le_expBallFloat A hs
        (Δt := halfPow (k - (i + 1)) Δt) (by rw [hsz]; positivity) E' hE'
      rwa [hsz] at hb

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
