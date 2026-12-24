module

public import CORALean.ContDynamics.LinearSys.Operations.ReachKrylovSoundFloat
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyKrylovWindowsFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpBallFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.NormLeOfSumAbsLe
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.VerifyCorrectionStateFloat
public import CORALean.ContDynamics.LinearSys.Theorems.DotProductLeOfMemInputReach
public import CORALean.ContDynamics.LinParamSys.Theorems.MapMEqSome
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MulBetweenCorners
public import CORALean.ContSet.Zonotope.Float.Theorems.LinCombOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.OfEntryBoundsOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.PlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ReduceGirardOuter

@[expose] public section

/-!
# The sound Krylov reach encloses every output of the system

[1, Alg. 2] in floats, as `Krylov.reach_subset_alg2Corrected` over ℝ, with no hypothesis on the
Krylov data: the windows are built from `A` with their error ([2, Thm. 3],
`LinearSys.verifyKrylovWindowsFloat_sound`). In a window `C e^{tA} v = ν C V ψ(τ) + C e` and
`ψ(τ) = (1 - θ) ψ_j + θ ψ_{j+1} + Φ ψ_j` ([1, Thm. III.2] in the subspace); summed with the
coefficients of `x₀`, the ends lie in the end zonotopes and their combination in `linComb`. The
input is not [1, Cor. IV.2], which needs `e^{Aδ}`'s remainder in `ℝⁿˣⁿ`: its solution is bounded
row by row by the integrand's box over each step (`LinearSys.dotProduct_le_of_mem_inputReach`),
which needs only the subspaces of `B`'s columns and covers constant inputs and their curvature.

## Inputs
* `sys` – the system, whose matrix `A` the reach runs on
* `p` – Newton steps per norm
* `q` – squarings of the exponential
* `εb` – breakdown threshold of Arnoldi
* `B` – float input matrix
* `C` – float output matrix
* `c` – float center of the initial set
* `G` – float generators of the initial set
* `cU` – float center of the input set
* `GU` – float generators of the input set
* `plans` – the windows' orders and steps per vector
* `cert` – Lyapunov certificate of `A`, if any
* `Δt` – float step size
* `N` – number of steps
* `ρ` – zonotope order of the reduction

## Hypotheses
* none

## Conclusion
* there are `N` pairs, and every output of the system lies in the set of its step

## References

* [1] [M. Althoff. "Reachability Analysis of Large Linear Systems with Uncertain Inputs in the
      Krylov Subspace". IEEE Transactions on Automatic Control,
      2020.](../../../../../references/2020/althoff-tac-krylov.md)
* [2] [T. Jawecki, W. Auzinger and O. Koch. "Computable upper error bounds for Krylov approximations
      to matrix exponentials and associated φ-functions". BIT Numerical Mathematics,
      2020.](../../../../../references/2020/jawecki-bit-krylov-error-bounds.md)
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix NormedSpace Pointwise

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m o h u : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] in
/-- A stored vector is the vector. -/
private theorem LinearSys.aux_table {k : ℕ} (v : Vec 𝕋 k) : LinearSys.step_krylovTable v = v := by
  funext i
  simp [LinearSys.step_krylovTable]

/-- The interval dot product holds every dot product of its members. -/
private theorem LinearSys.aux_dot {k : ℕ} {a b c d : Vec 𝕋 k} {x y : Vec ℝ k}
    (hx : ∀ l, toReal (a l) ≤ x l ∧ x l ≤ toReal (b l))
    (hy : ∀ l, toReal (c l) ≤ y l ∧ y l ≤ toReal (d l)) : -- --- CONCL ---
    toReal (LinearSys.step_krylovDot a b c d).1 ≤ x ⬝ᵥ y ∧
      x ⬝ᵥ y ≤ toReal (LinearSys.step_krylovDot a b c d).2 := by -- --- PROOF ---
  have h := fun l => Interval.mul_between_corners (hx l).1 (hx l).2 (hy l).1 (hy l).2
  exact ⟨le_trans (sumDown_le_sum _) (Finset.sum_le_sum fun l _ => (h l).1),
    le_trans (Finset.sum_le_sum fun l _ => (h l).2) (sum_le_sumUp _)⟩

/-- An entry within `[lo, hi]` has magnitude at most `step_krylovMagnitude`. -/
private theorem LinearSys.aux_magnitude {k : ℕ} (I : Interval (Vec 𝕋 k)) {x : ℝ} (l : Fin k)
    (hx : toReal (I.inf l) ≤ x ∧ x ≤ toReal (I.sup l)) : -- --- CONCL ---
    |x| ≤ toReal (LinearSys.step_krylovMagnitude I l) := by -- --- PROOF ---
  simp only [LinearSys.step_krylovMagnitude, toReal_maximum, toReal_absolute]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    exact le_trans (le_trans hx.2 (le_abs_self _)) (le_max_right _ _)
  · rw [abs_of_nonpos h]
    exact le_trans (le_trans (neg_le_neg hx.1) (neg_le_abs _)) (le_max_left _ _)

/-- A row within `[lo, hi]` makes of a vector within `w E` at most `Σ |·|_l w_l` times `E`. -/
private theorem LinearSys.aux_mag {k : ℕ} (lo hi w : Vec 𝕋 k) {x e : Vec ℝ k} {E : ℝ}
    (hE : 0 ≤ E) (hx : ∀ l, toReal (lo l) ≤ x l ∧ x l ≤ toReal (hi l))
    (he : ∀ l, |e l| ≤ toReal (w l) * E) : -- --- CONCL ---
    |x ⬝ᵥ e| ≤ toReal (sumUp fun l =>
      mulUp (LinearSys.step_krylovMagnitude ⟨lo, hi⟩ l) (w l)) * E := by -- --- PROOF ---
  set M := fun l => LinearSys.step_krylovMagnitude (⟨lo, hi⟩ : Interval (Vec 𝕋 k)) l
  have hM : ∀ l, |x l| ≤ toReal (M l) := fun l => LinearSys.aux_magnitude _ l (hx l)
  calc |x ⬝ᵥ e| ≤ ∑ l, |x l| * |e l| := by
        unfold dotProduct
        exact le_trans (Finset.abs_sum_le_sum_abs _ _)
          (le_of_eq (Finset.sum_congr rfl fun l _ => abs_mul _ _))
    _ ≤ ∑ l, toReal (mulUp (M l) (w l)) * E := Finset.sum_le_sum fun l _ => by
        calc |x l| * |e l| ≤ toReal (M l) * (toReal (w l) * E) :=
              mul_le_mul (hM l) (he l) (abs_nonneg _) (le_trans (abs_nonneg _) (hM l))
          _ = toReal (M l) * toReal (w l) * E := by ring
          _ ≤ toReal (mulUp (M l) (w l)) * E :=
              mul_le_mul_of_nonneg_right (mul_le_mulUp _ _) hE
    _ = (∑ l, toReal (mulUp (M l) (w l))) * E := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_le_sumUp _) hE

/-- A row of `[P]` makes of a vector within `w E` at most its `step_krylovRowMag` times `E`. -/
private theorem LinearSys.aux_rowMag {r k : ℕ} (P : Interval (Mat 𝕋 r k)) (w : Vec 𝕋 k)
    {M : Mat ℝ r k} (hM : ∀ i l, toReal (P.inf i l) ≤ M i l ∧ M i l ≤ toReal (P.sup i l))
    {e : Vec ℝ k} {E : ℝ} (hE : 0 ≤ E) (he : ∀ l, |e l| ≤ toReal (w l) * E) (i : Fin r) :
    |(M *ᵥ e) i| ≤ toReal (LinearSys.step_krylovRowMag P w i) * E := by
  rw [LinearSys.step_krylovRowMag, LinearSys.aux_table]
  exact LinearSys.aux_mag (P.inf i) (P.sup i) w hE (hM i) he

/-- `[P]` times a box holds `M x` for every `M` of `[P]` and `x` of the box. -/
private theorem LinearSys.aux_apply {r k : ℕ} (P : Interval (Mat 𝕋 r k)) {M : Mat ℝ r k}
    (hM : ∀ i l, toReal (P.inf i l) ≤ M i l ∧ M i l ≤ toReal (P.sup i l)) {lo hi : Vec 𝕋 k}
    {x : Vec ℝ k} (hx : ∀ l, toReal (lo l) ≤ x l ∧ x l ≤ toReal (hi l)) :
    M *ᵥ x ∈ (LinearSys.step_krylovApply P lo hi).toSet := by
  rw [Interval.mem_vec_iff]
  intro i
  simp only [LinearSys.step_krylovApply, Interval.materialise_eq]
  exact LinearSys.aux_dot (hM i) hx

/-- The rows of a window hold `ν C V`. -/
private theorem LinearSys.aux_rows (C : Mat 𝕋 o n)
    (W : LinearSys.VerifyKrylovWindow 𝕋 n) : -- --- CONCL ---
    ∀ r l, toReal ((LinearSys.step_krylovRows C W).inf r l) ≤
        (toReal W.ν • (toRealMat C * toRealMat W.V)) r l ∧
      (toReal W.ν • (toRealMat C * toRealMat W.V)) r l ≤
        toReal ((LinearSys.step_krylovRows C W).sup r l) := by -- --- PROOF ---
  intro r l
  have hx : (toReal W.ν • (toRealMat C * toRealMat W.V)) r l
      = toReal W.ν * ∑ i, toReal (C r i) * toReal (W.V i l) := by
    simp [Matrix.mul_apply, toRealMat]
  rw [hx]
  simp only [LinearSys.step_krylovRows, Interval.materialiseMat_eq]
  exact Interval.mul_between_corners le_rfl le_rfl (dotDown_le _ _) (le_dotUp _ _)

/-- A matrix whose balanced norm is at most `r` maps a vector within `s X` into one within
`s r X`, entry by entry. -/
private theorem LinearSys.aux_scaled_mulVec {k : ℕ} {s : Vec ℝ k} (hs : ∀ l, 0 < s l)
    (M : Mat ℝ k k) {r X : ℝ} (hM : ‖Real.MatExp.scaleConj s M‖ ≤ r) (hX : 0 ≤ X) {x : Vec ℝ k}
    (hx : ∀ l, |x l| ≤ s l * X) : -- --- CONCL ---
    ∀ l, |(M *ᵥ x) l| ≤ s l * (r * X) := by -- --- PROOF ---
  intro l
  set v : Vec ℝ k := fun j => x j / s j with hv
  have hvn : ‖v‖ ≤ X := (pi_norm_le_iff_of_nonneg hX).mpr fun j => by
    rw [Real.norm_eq_abs, hv, abs_div, abs_of_pos (hs j), div_le_iff₀ (hs j)]
    linarith [hx j]
  have hxv : x = diagonal s *ᵥ v := funext fun j => by
    rw [mulVec_diagonal, hv]; field_simp [(hs j).ne']
  have hC : (Real.MatExp.scaleConj s M *ᵥ v) l = (M *ᵥ x) l / s l := by
    rw [Real.MatExp.scaleConj, ← mulVec_mulVec, ← mulVec_mulVec, ← hxv, mulVec_diagonal]
    rw [div_eq_inv_mul]
  have hb : |(Real.MatExp.scaleConj s M *ᵥ v) l| ≤ r * X :=
    calc |(Real.MatExp.scaleConj s M *ᵥ v) l| ≤ ‖Real.MatExp.scaleConj s M *ᵥ v‖ :=
          (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ l)
      _ ≤ ‖Real.MatExp.scaleConj s M‖ * ‖v‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ r * X := mul_le_mul hM hvn (norm_nonneg _) (le_trans (norm_nonneg _) hM)
  rw [hC, abs_div, abs_of_pos (hs l), div_le_iff₀ (hs l)] at hb
  linarith

/-- The balanced similarity is additive. -/
private theorem LinearSys.aux_scaleConj_add {k : ℕ} (s : Vec ℝ k) (M N : Mat ℝ k k) :
    Real.MatExp.scaleConj s (M + N) = Real.MatExp.scaleConj s M + Real.MatExp.scaleConj s N := by
  unfold Real.MatExp.scaleConj
  rw [Matrix.mul_add, Matrix.add_mul]

/-- The float balanced norm of `D̃` bounds its real one. -/
private theorem LinearSys.aux_norm_le_nD {k : ℕ} {s : Vec 𝕋 k} (hs : ∀ l, 0 < toReal (s l))
    (D : Mat 𝕋 k k) : -- --- CONCL ---
    ‖Real.MatExp.scaleConj (toRealVec s) (toRealMat D)‖ ≤ toReal (maximum FloatOps.zero
      (maximumOver fun l => sumUp fun j => divUp (mulUp (absolute (D l j)) (s j))
        (s l))) := by -- --- PROOF ---
  set f : Fin k → 𝕋 := fun l => sumUp fun j => divUp (mulUp (absolute (D l j)) (s j)) (s l)
  have hnn : 0 ≤ toReal (maximum FloatOps.zero (maximumOver f)) := by
    rw [toReal_maximum, toReal_zero]; exact le_max_left _ _
  refine Real.MatExp.norm_le_of_sum_abs_le _ hnn fun l => ?_
  have hrow : ∑ j, |Real.MatExp.scaleConj (toRealVec s) (toRealMat D) l j| ≤ toReal (f l) := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_le_sumUp _)
    have happ : Real.MatExp.scaleConj (toRealVec s) (toRealMat D) l j
        = toReal (D l j) * toReal (s j) / toReal (s l) := by
      simp [Real.MatExp.scaleConj, Matrix.mul_diagonal, Matrix.diagonal_mul, toRealVec,
        toRealMat]; ring
    rw [happ, abs_div, abs_mul, abs_of_pos (hs j), abs_of_pos (hs l)]
    have h1 := mul_le_mulUp (absolute (D l j)) (s j)
    rw [toReal_absolute] at h1
    exact le_trans (div_le_div_of_nonneg_right h1 (hs l).le) (div_le_divUp _ _ (hs l))
  refine le_trans hrow (le_trans (le_maximumOver f l) ?_)
  rw [toReal_maximum]; exact le_max_right _ _

/-- What a window's setup at `Δt > 0` certifies: positive scales, the ball of `e^{HΔt}`, the norm
of its center, the correction matrix, and `g` the row magnitudes of `[F]`. -/
private theorem LinearSys.aux_setup (W : LinearSys.VerifyKrylovWindow 𝕋 n) {Δt : 𝕋}
    (hΔt : 0 < toReal Δt) {s : Vec 𝕋 W.k} {D : Mat 𝕋 W.k W.k} {rD nD : 𝕋}
    {F : Interval (Mat 𝕋 W.k W.k)} {g : Vec 𝕋 W.k}
    (hS : LinearSys.step_krylovSetup W Δt = some (s, D, rD, nD, F, g)) : -- --- CONCL ---
    (∀ l, 0 < toReal (s l)) ∧
    ‖Real.MatExp.scaleConj (toRealVec s) (exp (toReal Δt • toRealMat W.H) - toRealMat D)‖
      ≤ toReal rD ∧
    ‖Real.MatExp.scaleConj (toRealVec s) (toRealMat D)‖ ≤ toReal nD ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ toReal Δt → exp (t • toRealMat W.H) - 1 -
      (t / toReal Δt) • (exp (toReal Δt • toRealMat W.H) - 1) ∈ F.toSet) ∧
    g = LinearSys.step_krylovRowMag F s := by -- --- PROOF ---
  have key : ∀ (hpos : (List.finRange W.k).all
      (fun l => ltStrict FloatOps.zero ((MatExp.balanceScalesFloat W.H).sup l)) = true)
      (D' : Mat 𝕋 W.k W.k) (rD' : 𝕋) (η : ℕ) (F' : Interval (Mat 𝕋 W.k W.k)),
      MatExp.expBallFloat W.H ((MatExp.balanceScalesFloat W.H).sup) Δt = some (D', rD') →
      MatExp.verifyCorrectionStateFloat W.H ((MatExp.balanceScalesFloat W.H).sup) Δt =
          some (η, F') →
      LinearSys.step_krylovSetup W Δt = some ((MatExp.balanceScalesFloat W.H).sup, D', rD',
        maximum FloatOps.zero (maximumOver fun l => sumUp fun j =>
          divUp (mulUp (absolute (D' l j)) ((MatExp.balanceScalesFloat W.H).sup j))
            ((MatExp.balanceScalesFloat W.H).sup l)), F',
        LinearSys.step_krylovRowMag F' ((MatExp.balanceScalesFloat W.H).sup)) := by
    intro hpos D' rD' η F' hb hc
    unfold LinearSys.step_krylovSetup
    rw [if_neg (by rw [hpos]; decide), hb, hc]
  -- every other case is `none`
  cases hpos : (List.finRange W.k).all
      (fun l => ltStrict FloatOps.zero ((MatExp.balanceScalesFloat W.H).sup l)) with
  | false =>
    exfalso
    unfold LinearSys.step_krylovSetup at hS
    dsimp only at hS
    rw [if_pos (by rw [hpos]; decide)] at hS
    cases hS
  | true =>
  have hs : ∀ l, 0 < toReal ((MatExp.balanceScalesFloat W.H).sup l) := fun l => by
    have := toReal_lt_of_ltStrict (List.all_eq_true.mp hpos l (List.mem_finRange l))
    rwa [toReal_zero] at this
  -- the ball and the correction matrix both exist, else the setup is none
  have hnone : ∀ (o₁ : Option (Mat 𝕋 W.k W.k × 𝕋)) (o₂ : Option (ℕ × Interval (Mat 𝕋 W.k W.k))),
      MatExp.expBallFloat W.H ((MatExp.balanceScalesFloat W.H).sup) Δt = o₁ →
      MatExp.verifyCorrectionStateFloat W.H ((MatExp.balanceScalesFloat W.H).sup) Δt = o₂ →
      (o₁ = none ∨ o₂ = none) → False := by
    intro o₁ o₂ h₁ h₂ h
    unfold LinearSys.step_krylovSetup at hS
    dsimp only at hS
    rw [if_neg (by rw [hpos]; decide), h₁, h₂] at hS
    rcases h with rfl | rfl
    · cases hS
    · rcases o₁ with _ | ⟨_, _⟩ <;> cases hS
  rcases hb : MatExp.expBallFloat W.H ((MatExp.balanceScalesFloat W.H).sup) Δt with _ | ⟨D', rD'⟩
  · exact (hnone _ _ hb rfl (Or.inl rfl)).elim
  rcases hc : MatExp.verifyCorrectionStateFloat W.H ((MatExp.balanceScalesFloat W.H).sup) Δt
    with _ | ⟨η, F'⟩
  · exact (hnone _ _ hb hc (Or.inr rfl)).elim
  -- the setup's parts, and the enclosures they carry
  rw [key hpos D' rD' η F' hb hc] at hS
  simp only [Option.some.injEq, Prod.mk.injEq] at hS
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hS
  exact ⟨hs, MatExp.norm_scaleConj_exp_sub_le_expBallFloat W.H hs hΔt.le (D', rD')
      (Option.mem_def.mpr hb),
    LinearSys.aux_norm_le_nD hs D', fun t ht0 htr =>
      MatExp.expDiff_mem_verifyCorrectionStateFloat W.H hs hΔt (η, F') (Option.mem_def.mpr hc) t
        ht0 htr, rfl⟩

/-- The iterate's error after a step: `e^{HΔt}` carries `E` by `‖D̃‖ + r`, the ball adds
`r ‖ŷ‖`, the rounding of `D̃ ŷ` its gap. -/
private theorem LinearSys.aux_error_step {k : ℕ} {s : Vec 𝕋 k} (hs : ∀ l, 0 < toReal (s l))
    {D : Mat 𝕋 k k} {rD nD E : 𝕋} {M : Mat ℝ k k}
    (hrD : ‖Real.MatExp.scaleConj (toRealVec s) (M - toRealMat D)‖ ≤ toReal rD)
    (hnD : ‖Real.MatExp.scaleConj (toRealVec s) (toRealMat D)‖ ≤ toReal nD)
    (hE : 0 ≤ toReal E) {ψ : Vec ℝ k} {y : Vec 𝕋 k}
    (hψ : ∀ l, |ψ l - toReal (y l)| ≤ toReal (s l) * toReal E) : -- --- CONCL ---
    let Dy : Interval (Vec 𝕋 k) := (⟨mulVecDown D y, mulVecUp D y⟩ : Interval _).materialise
    let ym := maximumOver fun l => divUp (absolute (y l)) (s l)
    let gap := maximumOver fun l => divUp (subUp (Dy.sup l) (Dy.inf l)) (s l)
    let E' := maximum E (addUp (addUp (mulUp (addUp nD rD) E) (mulUp rD ym)) gap)
    toReal E ≤ toReal E' ∧
      ∀ l, |(M *ᵥ ψ) l - toReal (Dy.sup l)| ≤ toReal (s l) * toReal E' := by -- --- PROOF ---
  intro Dy ym gap E'
  have hs' : ∀ l, 0 < toRealVec s l := hs
  have hrD0 : 0 ≤ toReal rD := le_trans (norm_nonneg _) hrD
  have hnD0 : 0 ≤ toReal nD := le_trans (norm_nonneg _) hnD
  have hE'1 : toReal E ≤ toReal E' := by
    simp only [E', toReal_maximum]; exact le_max_left _ _
  refine ⟨hE'1, fun l => ?_⟩
  -- the scaled norm of `M` by the ball, and `ŷ`'s size
  have hM : ‖Real.MatExp.scaleConj (toRealVec s) M‖ ≤ toReal nD + toReal rD := by
    have h := LinearSys.aux_scaleConj_add (toRealVec s) (toRealMat D) (M - toRealMat D)
    rw [add_sub_cancel] at h
    rw [h]; exact le_trans (norm_add_le _ _) (by linarith)
  have hym : 0 ≤ toReal ym :=
    le_trans (div_nonneg (abs_nonneg (toReal (y l))) (hs l).le) (le_trans
      (by rw [← toReal_absolute]; exact div_le_divUp _ _ (hs l))
      (le_maximumOver (fun l => divUp (absolute (y l)) (s l)) l))
  have hyb : ∀ j, |toRealVec y j| ≤ toRealVec s j * toReal ym := fun j => by
    have h1 := le_trans (div_le_divUp (absolute (y j)) (s j) (hs j))
      (le_maximumOver (fun l => divUp (absolute (y l)) (s l)) j)
    rw [toReal_absolute, div_le_iff₀ (hs j)] at h1
    simp only [toRealVec]; linarith
  have e1 := LinearSys.aux_scaled_mulVec hs' M hM hE (x := ψ - toRealVec y) (fun j => hψ j) l
  have e2 := LinearSys.aux_scaled_mulVec hs' (M - toRealMat D) hrD hym hyb l
  -- the rounding of `D̃ ŷ`, within the gap
  have hdn : toReal (Dy.inf l) ≤ (toRealMat D *ᵥ toRealVec y) l := by
    simp only [Dy, Interval.materialise_eq, mulVecDown]; exact dotDown_le _ _
  have hup : (toRealMat D *ᵥ toRealVec y) l ≤ toReal (Dy.sup l) := by
    simp only [Dy, Interval.materialise_eq, mulVecUp]; exact le_dotUp _ _
  have hgap : toReal (Dy.sup l) - toReal (Dy.inf l) ≤ toReal (s l) * toReal gap := by
    have h1 := le_trans (div_le_divUp (subUp (Dy.sup l) (Dy.inf l)) (s l) (hs l))
      (le_maximumOver (fun l => divUp (subUp (Dy.sup l) (Dy.inf l)) (s l)) l)
    rw [div_le_iff₀ (hs l)] at h1
    linarith [sub_le_subUp (Dy.sup l) (Dy.inf l)]
  have hsplit : (M *ᵥ ψ) l - toReal (Dy.sup l) = (M *ᵥ (ψ - toRealVec y)) l
      + ((M - toRealMat D) *ᵥ toRealVec y) l + ((toRealMat D *ᵥ toRealVec y) l -
        toReal (Dy.sup l)) := by
    rw [mulVec_sub, sub_mulVec]; simp only [Pi.sub_apply]; ring
  rw [hsplit]
  -- the three parts sum to at most `s_l E'`
  have hsum : toReal (s l) * ((toReal nD + toReal rD) * toReal E) + toReal (s l) *
      (toReal rD * toReal ym) + toReal (s l) * toReal gap ≤ toReal (s l) * toReal E' := by
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hs l).le
    simp only [E', toReal_maximum]
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (add_le_addUp _ _)
    refine add_le_add (le_trans ?_ (add_le_addUp _ _)) le_rfl
    refine add_le_add (le_trans ?_ (mul_le_mulUp _ _)) (mul_le_mulUp _ _)
    exact mul_le_mul_of_nonneg_right (add_le_addUp _ _) hE
  simp only [toRealVec] at e1 e2
  calc |(M *ᵥ (ψ - toRealVec y)) l + ((M - toRealMat D) *ᵥ toRealVec y) l +
        ((toRealMat D *ᵥ toRealVec y) l - toReal (Dy.sup l))|
      ≤ |(M *ᵥ (ψ - toRealVec y)) l| + |((M - toRealMat D) *ᵥ toRealVec y) l| +
        |(toRealMat D *ᵥ toRealVec y) l - toReal (Dy.sup l)| := abs_add_three _ _ _
    _ ≤ _ := by
        have h3 : |(toRealMat D *ᵥ toRealVec y) l - toReal (Dy.sup l)| ≤ toReal (s l) *
            toReal gap := by
          rw [abs_le]; constructor <;> linarith
        linarith

/-- `e^{(a+b)M} = e^{aM} e^{bM}`. -/
private theorem LinearSys.aux_exp_add {k : ℕ} (M : Mat ℝ k k) (a b : ℝ) :
    exp ((a + b) • M) = exp (a • M) * exp (b • M) := by
  have hc : Commute (a • M) (b • M) := ((Commute.refl M).smul_left a).smul_right b
  rw [add_smul]
  exact exp_add_of_commute hc

/-- What a vector's step `j` says of its outputs: on the step, `C e^{tA} v` is the combination of
the two ends `a + δs`, `b + δe` (`a`, `b` in the boxes, `δ` within the radii) plus the curvature
and the window's error; at the end of the step it is `b + δe` plus the error. -/
private def LinearSys.aux_Holds (C : Mat 𝕋 o n) (A : Mat ℝ n n) (v : Vec ℝ n) (Δ : ℝ) (j : ℕ)
    (R : LinearSys.KrylovTrackStep 𝕋 o) : Prop :=
  ∃ a b : Vec ℝ o, a ∈ R.start.toSet ∧ b ∈ R.stop.toSet ∧
    (∀ t : ℝ, (j : ℝ) * Δ ≤ t → t ≤ ((j : ℝ) + 1) * Δ → ∃ δs δe κ ε : Vec ℝ o,
      (∀ r, |δs r| ≤ toReal (R.startErr r)) ∧ (∀ r, |δe r| ≤ toReal (R.stopErr r)) ∧
      κ ∈ R.curv.toSet ∧ (∀ r, |ε r| ≤ toReal (R.err r)) ∧
      toRealMat C *ᵥ (exp (t • A) *ᵥ v) = (1 - (t - j * Δ) / Δ) • (a + δs) +
        ((t - j * Δ) / Δ) • (b + δe) + κ + ε) ∧
    ∃ δe ε : Vec ℝ o, (∀ r, |δe r| ≤ toReal (R.stopErr r)) ∧ (∀ r, |ε r| ≤ toReal (R.err r)) ∧
      toRealMat C *ᵥ (exp ((((j : ℝ) + 1) * Δ) • A) *ᵥ v) = b + δe + ε

/-- `C` times a window's approximation is the rows `ν C V` times `ψ`. -/
private theorem LinearSys.aux_mulVec_window (C : Mat 𝕋 o n) (W : LinearSys.VerifyKrylovWindow 𝕋 n)
    (ψ : Vec ℝ W.k) (e : Vec ℝ n) :
    toRealMat C *ᵥ (toReal W.ν • (toRealMat W.V *ᵥ ψ) + e) =
      (toReal W.ν • (toRealMat C * toRealMat W.V)) *ᵥ ψ + toRealMat C *ᵥ e := by
  rw [mulVec_add, mulVec_smul, mulVec_mulVec, smul_mulVec]

/-- The window's error seen through row `r` of `C` is within `|C_r| err`. -/
private theorem LinearSys.aux_err_row (C : Mat 𝕋 o n) (rows : Vec 𝕋 o)
    (hrows : ∀ r, ‖fun i => toReal (C r i)‖₂ ≤ toReal (rows r)) {x : 𝕋}
    {e : Vec ℝ n} (he : ‖e‖₂ ≤ toReal x) (r : Fin o) : -- --- CONCL ---
    |(toRealMat C *ᵥ e) r| ≤
      toReal (LinearSys.step_krylovTable (fun r => mulUp (rows r) x) r) := by -- --- PROOF ---
  rw [LinearSys.aux_table]
  calc |(toRealMat C *ᵥ e) r| = |(fun i => toReal (C r i)) ⬝ᵥ e| := rfl
    _ ≤ ‖fun i => toReal (C r i)‖₂ * ‖e‖₂ := abs_dotProduct_le_norm₂_mul_norm₂ _ _
    _ ≤ toReal (rows r) * toReal x :=
        mul_le_mul (hrows r) he (norm₂_nonneg _) (le_trans (norm₂_nonneg _) (hrows r))
    _ ≤ _ := mul_le_mulUp _ _

-- the step's record is unfolded through many `set` abbreviations, each checked by `isDefEq`
set_option maxHeartbeats 1000000 in
/-- One step of a vector in its window: its record holds the step `O + i`, and the next iterate
is within `s E'` of `e^{(i+1)ΔH} e₁`. -/
private theorem LinearSys.aux_one_step (C : Mat 𝕋 o n) (rows : Vec 𝕋 o)
    (hrows : ∀ r, ‖fun i => toReal (C r i)‖₂ ≤ toReal (rows r)) (A : Mat ℝ n n) (v : Vec ℝ n)
    (W : LinearSys.VerifyKrylovWindow 𝕋 n) {Δt : 𝕋} (hΔt : 0 < toReal Δt)
    {s : Vec 𝕋 W.k} {D : Mat 𝕋 W.k W.k} {rD nD : 𝕋} {F : Interval (Mat 𝕋 W.k W.k)}
    {g : Vec 𝕋 W.k} (hS : LinearSys.step_krylovSetup W Δt = some (s, D, rD, nD, F, g))
    (O K i : ℕ) (hiK : i + 1 ≤ K)
    (hwin : ∀ τ : ℝ, 0 ≤ τ → τ ≤ (K : ℝ) * toReal Δt → ∃ e : Vec ℝ n, ‖e‖₂ ≤ toReal W.err ∧
      exp (((O : ℝ) * toReal Δt + τ) • A) *ᵥ v = toReal W.ν • (toRealMat W.V *ᵥ
        (exp (τ • toRealMat W.H) *ᵥ fun l => if l.val = 0 then 1 else 0)) + e)
    {y : Vec 𝕋 W.k} {E : 𝕋} (hE : 0 ≤ toReal E)
    (hψ : ∀ l, |(exp (((i : ℝ) * toReal Δt) • toRealMat W.H) *ᵥ
      fun l => if l.val = 0 then 1 else 0) l - toReal (y l)| ≤
        toReal (s l) * toReal E) : -- --- CONCL ---
    let res := LinearSys.step_krylovStep (LinearSys.step_krylovRows C W)
      (LinearSys.step_krylovRowMag (LinearSys.step_krylovRows C W) s)
      (LinearSys.step_krylovRowMag (LinearSys.step_krylovRows C W) g)
      (LinearSys.step_krylovTable fun r => mulUp (rows r) W.err) s D rD nD F y E
    LinearSys.aux_Holds C A v (toReal Δt) (O + i) res.1 ∧ 0 ≤ toReal res.2.2 ∧
      ∀ l, |(exp ((((i + 1 : ℕ) : ℝ) * toReal Δt) • toRealMat W.H) *ᵥ
        fun l => if l.val = 0 then 1 else 0) l - toReal (res.2.1 l)| ≤
          toReal (s l) * toReal res.2.2 := by -- --- PROOF ---
  intro res
  obtain ⟨hs, hrD, hnD, hF, rfl⟩ := LinearSys.aux_setup W hΔt hS
  set P := LinearSys.step_krylovRows C W with hP
  set Pm : Mat ℝ o W.k := toReal W.ν • (toRealMat C * toRealMat W.V) with hPm
  have hPP := LinearSys.aux_rows C W
  set H := toRealMat W.H with hH
  set e₁ : Vec ℝ W.k := fun l => if l.val = 0 then 1 else 0 with he₁
  set Δ := toReal Δt with hΔ
  set ψ₀ := exp (((i : ℝ) * Δ) • H) *ᵥ e₁ with hψ₀
  set E₁ := exp (Δ • H) with hE₁
  have hstep := LinearSys.aux_error_step hs hrD hnD hE (ψ := ψ₀) hψ
  dsimp only at hstep
  have hψ₁ : exp ((((i + 1 : ℕ) : ℝ) * Δ) • H) *ᵥ e₁ = E₁ *ᵥ ψ₀ := by
    rw [hψ₀, mulVec_mulVec, ← LinearSys.aux_exp_add]; push_cast; ring_nf
  have herr0 : 0 ≤ toReal W.err := by
    obtain ⟨e, he, -⟩ := hwin 0 le_rfl (mul_nonneg (Nat.cast_nonneg _) hΔt.le)
    exact le_trans (norm₂_nonneg _) he
  -- the record's parts, by name
  set Dy : Interval (Vec 𝕋 W.k) := (⟨mulVecDown D y, mulVecUp D y⟩ : Interval _).materialise
  set E' := maximum E (addUp (addUp (mulUp (addUp nD rD) E)
    (mulUp rD (maximumOver fun l => divUp (absolute (y l)) (s l))))
    (maximumOver fun l => divUp (subUp (Dy.sup l) (Dy.inf l)) (s l))) with hE'def
  have hres2 : res.2.2 = E' := rfl
  have hres1 : res.2.1 = Dy.sup := rfl
  have hE' : toReal E ≤ toReal E' := hstep.1
  refine ⟨?_, by rw [hres2]; linarith, fun l => by rw [hres1, hres2, hψ₁]; exact hstep.2 l⟩
  -- the boxes of the ends and the radii of the iterates' errors
  have hy0 : ∀ l, toReal (y l) ≤ toRealVec y l ∧ toRealVec y l ≤ toReal (y l) :=
    fun l => ⟨le_rfl, le_rfl⟩
  have hy1 : ∀ l, toReal (Dy.sup l) ≤ toRealVec Dy.sup l ∧ toRealVec Dy.sup l ≤ toReal (Dy.sup l) :=
    fun l => ⟨le_rfl, le_rfl⟩
  have hδs : ∀ r, |(Pm *ᵥ (ψ₀ - toRealVec y)) r| ≤ toReal (res.1.startErr r) := fun r =>
    le_trans (LinearSys.aux_rowMag P s hPP hE (fun l => hψ l) r) (mul_le_mulUp _ _)
  have hδe : ∀ r, |(Pm *ᵥ (E₁ *ᵥ ψ₀ - toRealVec Dy.sup)) r| ≤ toReal (res.1.stopErr r) :=
    fun r => le_trans (LinearSys.aux_rowMag P s hPP (le_trans hE hE') (fun l => hstep.2 l) r)
      (mul_le_mulUp _ _)
  refine ⟨Pm *ᵥ toRealVec y, Pm *ᵥ toRealVec Dy.sup, LinearSys.aux_apply P hPP hy0,
    LinearSys.aux_apply P hPP hy1, fun t ht1 ht2 => ?_, ?_⟩
  · -- a time of the step: the window's local time `τ = t - O Δ` in its step `i`
    set τ := t - (O : ℝ) * Δ with hτ
    have hOi : (((O + i : ℕ) : ℝ)) = (O : ℝ) + i := by push_cast; ring
    rw [hOi] at ht1 ht2
    obtain ⟨e, he, heq⟩ := hwin τ (by nlinarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])
      (le_trans (by nlinarith) (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hiK : ((i : ℝ) + 1) ≤ K) hΔt.le))
    rw [show (O : ℝ) * Δ + τ = t by rw [hτ]; ring] at heq
    -- `ψ(τ) = (1 - θ) ψ_i + θ ψ_{i+1} + Φ ψ_i`
    set t' := τ - (i : ℝ) * Δ with ht'
    have ht0 : 0 ≤ t' := by linarith
    have ht1' : t' ≤ Δ := by linarith
    set θ := t' / Δ with hθ
    set Φ := exp (t' • H) - 1 - θ • (E₁ - 1) with hΦ
    have hΦF := Interval.mem_mat_iff.mp (hF t' ht0 ht1')
    have hψτ : exp (τ • H) *ᵥ e₁ = (1 - θ) • ψ₀ + θ • (E₁ *ᵥ ψ₀) + Φ *ᵥ ψ₀ := by
      have hτ' : τ = t' + (i : ℝ) * Δ := by rw [ht']; ring
      have hexp : exp (t' • H) = 1 + θ • (E₁ - 1) + Φ := by rw [hΦ]; abel
      rw [hτ', LinearSys.aux_exp_add, ← mulVec_mulVec, ← hψ₀, hexp, add_mulVec, add_mulVec,
        smul_mulVec, sub_mulVec, one_mulVec]
      module
    have hθeq : (t - (((O + i : ℕ) : ℝ)) * Δ) / Δ = θ := by
      rw [hθ, ht', hτ]; push_cast; ring_nf
    refine ⟨Pm *ᵥ (ψ₀ - toRealVec y), Pm *ᵥ (E₁ *ᵥ ψ₀ - toRealVec Dy.sup), Pm *ᵥ (Φ *ᵥ ψ₀),
      toRealMat C *ᵥ e, hδs, hδe, ?_, fun r => ?_, ?_⟩
    · -- the curvature: `[P] [F] ŷ` and `[P] Φ (ψ_i - ŷ)` within `magG E`
      rw [Interval.mem_vec_iff]
      intro r
      have hFy : Φ *ᵥ toRealVec y ∈ (LinearSys.step_krylovApply F y y).toSet :=
        LinearSys.aux_apply F (fun a b => hΦF a b) hy0
      rw [Interval.mem_vec_iff] at hFy
      have hK := LinearSys.aux_apply P hPP hFy
      rw [Interval.mem_vec_iff] at hK
      have hg := LinearSys.aux_rowMag P (LinearSys.step_krylovRowMag F s) hPP hE
        (e := Φ *ᵥ (ψ₀ - toRealVec y)) (fun l => LinearSys.aux_rowMag F s (fun a b => hΦF a b)
          hE (fun l => hψ l) l) r
      -- `P Φ ψ` is `P Φ ŷ`, in the box, plus `P Φ (ψ - ŷ)`, within `magG E`
      have hsplit : (Pm *ᵥ (Φ *ᵥ ψ₀)) r =
          (Pm *ᵥ (Φ *ᵥ toRealVec y)) r + (Pm *ᵥ (Φ *ᵥ (ψ₀ - toRealVec y))) r := by
        rw [mulVec_sub, mulVec_sub]; simp only [Pi.sub_apply]; ring
      -- the rounded bounds of the box, widened by `magG E`
      have hm := mul_le_mulUp (LinearSys.step_krylovRowMag P (LinearSys.step_krylovRowMag F s) r) E
      have hab := abs_le.mp hg
      have hK1 := (hK r).1
      have hK2 := (hK r).2
      refine ⟨?_, ?_⟩
      · rw [hsplit]
        have := subDown_le_sub (LinearSys.step_krylovApply P (LinearSys.step_krylovApply F y y).inf
          (LinearSys.step_krylovApply F y y).sup |>.inf r) (mulUp (LinearSys.step_krylovRowMag P
            (LinearSys.step_krylovRowMag F s) r) E)
        exact le_trans this (by linarith)
      · rw [hsplit]
        have := add_le_addUp (LinearSys.step_krylovApply P (LinearSys.step_krylovApply F y y).inf
          (LinearSys.step_krylovApply F y y).sup |>.sup r) (mulUp (LinearSys.step_krylovRowMag P
            (LinearSys.step_krylovRowMag F s) r) E)
        exact le_trans (by linarith) this
    · exact LinearSys.aux_err_row C rows hrows he r
    · rw [heq, LinearSys.aux_mulVec_window, hψτ, hθeq]
      rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, ← mulVec_add, ← mulVec_add,
        add_sub_cancel, add_sub_cancel]
  · -- the end of the step: `τ = (i + 1) Δ`
    obtain ⟨e, he, heq⟩ := hwin (((i : ℝ) + 1) * Δ) (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hiK) hΔt.le)
    refine ⟨Pm *ᵥ (E₁ *ᵥ ψ₀ - toRealVec Dy.sup), toRealMat C *ᵥ e, hδe,
      fun r => LinearSys.aux_err_row C rows hrows he r, ?_⟩
    have ht : ((((O + i : ℕ) : ℝ)) + 1) * Δ = (O : ℝ) * Δ + ((i : ℝ) + 1) * Δ := by
      push_cast; ring
    rw [ht, heq, LinearSys.aux_mulVec_window]
    have : exp ((((i : ℝ) + 1) * Δ) • H) *ᵥ e₁ = E₁ *ᵥ ψ₀ := by
      rw [← hψ₁]; push_cast; rfl
    rw [this, ← mulVec_add, add_sub_cancel]

/-- `L` steps of a vector in its window from local step `i`: every record holds its step. -/
private theorem LinearSys.aux_window_steps (C : Mat 𝕋 o n) (rows : Vec 𝕋 o)
    (hrows : ∀ r, ‖fun i => toReal (C r i)‖₂ ≤ toReal (rows r)) (A : Mat ℝ n n) (v : Vec ℝ n)
    (W : LinearSys.VerifyKrylovWindow 𝕋 n) {Δt : 𝕋} (hΔt : 0 < toReal Δt)
    {s : Vec 𝕋 W.k} {D : Mat 𝕋 W.k W.k} {rD nD : 𝕋} {F : Interval (Mat 𝕋 W.k W.k)}
    {g : Vec 𝕋 W.k} (hS : LinearSys.step_krylovSetup W Δt = some (s, D, rD, nD, F, g))
    (O K : ℕ)
    (hwin : ∀ τ : ℝ, 0 ≤ τ → τ ≤ (K : ℝ) * toReal Δt → ∃ e : Vec ℝ n, ‖e‖₂ ≤ toReal W.err ∧
      exp (((O : ℝ) * toReal Δt + τ) • A) *ᵥ v = toReal W.ν • (toRealMat W.V *ᵥ
        (exp (τ • toRealMat W.H) *ᵥ fun l => if l.val = 0 then 1 else 0)) + e) : -- --- CONCL ---
    ∀ (L i : ℕ) (y : Vec 𝕋 W.k) (E : 𝕋), i + L ≤ K → 0 ≤ toReal E →
      (∀ l, |(exp (((i : ℝ) * toReal Δt) • toRealMat W.H) *ᵥ
        fun l => if l.val = 0 then 1 else 0) l - toReal (y l)| ≤ toReal (s l) * toReal E) →
      ∀ out, out = (LinearSys.step_krylovWindowSteps (LinearSys.step_krylovRows C W)
        (LinearSys.step_krylovRowMag (LinearSys.step_krylovRows C W) s)
        (LinearSys.step_krylovRowMag (LinearSys.step_krylovRows C W) g)
        (LinearSys.step_krylovTable fun r => mulUp (rows r) W.err) s D rD nD F L y E) →
      out.length = L ∧ ∀ q (hq : q < out.length),
        LinearSys.aux_Holds C A v (toReal Δt) (O + i + q) out[q] := by -- --- PROOF ---
  intro L
  induction L with
  | zero =>
    intro i y E _ _ _ out hout
    subst hout
    exact ⟨rfl, fun q hq => absurd hq (by simp [LinearSys.step_krylovWindowSteps])⟩
  | succ L ih =>
  intro i y E hiL hE hψ out hout
  subst hout
  -- the first step, then the rest from its iterate
  have h1 := LinearSys.aux_one_step C rows hrows A v W hΔt hS O K i (by omega) hwin hE hψ
  dsimp only at h1
  obtain ⟨hH, hE', hψ'⟩ := h1
  have hrest := ih (i + 1) _ _ (by omega) hE' hψ' _ rfl
  simp only [LinearSys.step_krylovWindowSteps, List.length_cons]
  refine ⟨by rw [hrest.1], fun q hq => ?_⟩
  cases q with
  | zero => simpa using hH
  | succ q =>
    have := hrest.2 q (by simp at hq; omega)
    rw [show O + (i + 1) + q = O + i + (q + 1) by omega] at this
    simpa using this

/-- The steps of a vector through its windows from step `o`, `rem` of them: every record holds its
step. -/
private theorem LinearSys.aux_track (C : Mat 𝕋 o n) (rows : Vec 𝕋 o)
    (hrows : ∀ r, ‖fun i => toReal (C r i)‖₂ ≤ toReal (rows r)) (A : Mat ℝ n n) (v : Vec ℝ n)
    {Δt : 𝕋} (hΔt : 0 < toReal Δt) : -- --- CONCL ---
    ∀ (ws : List (LinearSys.VerifyKrylovWindow 𝕋 n)) (o' rem : ℕ),
      (∀ q (hq : q < ws.length) (τ : ℝ), 0 ≤ τ → τ ≤ (ws[q].steps : ℝ) * toReal Δt →
        ∃ e : Vec ℝ n, ‖e‖₂ ≤ toReal ws[q].err ∧
          exp ((((o' + ((ws.take q).map (·.steps)).sum : ℕ) : ℝ) * toReal Δt + τ) • A) *ᵥ v =
            toReal ws[q].ν • (toRealMat ws[q].V *ᵥ
              (exp (τ • toRealMat ws[q].H) *ᵥ fun l => if l.val = 0 then 1 else 0)) + e) →
      ∀ L, LinearSys.step_krylovTrack C rows Δt ws rem = some L → L.length = rem ∧
        ∀ j (hj : j < L.length),
          LinearSys.aux_Holds C A v (toReal Δt) (o' + j) L[j] := by -- --- PROOF ---
  intro ws
  induction ws with
  | nil =>
    intro o' rem _ L hL
    cases rem with
    | zero =>
      simp only [LinearSys.step_krylovTrack, Option.some.injEq] at hL
      subst hL; exact ⟨rfl, fun j hj => absurd hj (by simp)⟩
    | succ rem => simp [LinearSys.step_krylovTrack] at hL
  | cons W ws ih =>
  intro o' rem hw L hL
  cases rem with
  | zero =>
    simp only [LinearSys.step_krylovTrack, Option.some.injEq] at hL
    subst hL; exact ⟨rfl, fun j hj => absurd hj (by simp)⟩
  | succ rem =>
  -- the window's setup and the windows after it
  rw [LinearSys.step_krylovTrack] at hL
  rcases hS : LinearSys.step_krylovSetup W Δt with _ | ⟨s, D, rD, nD, F, g⟩
  · rw [hS] at hL; cases hL
  rw [hS] at hL
  dsimp only at hL
  set Lw := min W.steps (rem + 1) with hLw
  rcases hR : LinearSys.step_krylovTrack C rows Δt ws (rem + 1 - Lw) with _ | R
  · rw [hR] at hL; cases hL
  rw [hR] at hL
  simp only [Option.map_some, Option.some.injEq] at hL
  subst hL
  -- the first window, from `e₁` with no error
  have hw0 : ∀ τ : ℝ, 0 ≤ τ → τ ≤ (W.steps : ℝ) * toReal Δt → ∃ e : Vec ℝ n,
      ‖e‖₂ ≤ toReal W.err ∧ exp (((o' : ℝ) * toReal Δt + τ) • A) *ᵥ v = toReal W.ν •
        (toRealMat W.V *ᵥ (exp (τ • toRealMat W.H) *ᵥ fun l => if l.val = 0 then 1 else 0)) +
          e := by
    intro τ h0 h1
    obtain ⟨e, he, heq⟩ := hw 0 (by simp) τ h0 h1
    have h0' : ((o' + (((W :: ws).take 0).map (·.steps)).sum : ℕ) : ℝ) = o' := by simp
    rw [h0'] at heq
    exact ⟨e, he, heq⟩
  have hψ0 : ∀ l, |(exp ((((0 : ℕ) : ℝ) * toReal Δt) • toRealMat W.H) *ᵥ
      fun l => if l.val = 0 then 1 else 0) l -
      toReal ((fun l : Fin W.k => if l.val = 0 then (FloatOps.one : 𝕋) else FloatOps.zero) l)| ≤
        toReal (s l) * toReal (FloatOps.zero : 𝕋) := fun l => by
    simp only [Nat.cast_zero, zero_mul, zero_smul, exp_zero, one_mulVec, toReal_zero, mul_zero]
    split_ifs <;> simp [SoundFloatArithmetic.toReal_one, SoundFloatArithmetic.toReal_zero]
  have hst := LinearSys.aux_window_steps C rows hrows A v W hΔt hS o' W.steps hw0 Lw 0 _
    FloatOps.zero (by omega) (by rw [toReal_zero]) hψ0 _ rfl
  -- the windows after it, from step `o' + steps`
  have hrest := ih (o' + W.steps) (rem + 1 - Lw) (fun q hq τ h0 h1 => by
      obtain ⟨e, he, heq⟩ := hw (q + 1) (by simp; omega) τ h0 h1
      have hsum : o' + (((W :: ws).take (q + 1)).map (·.steps)).sum =
          o' + W.steps + ((ws.take q).map (·.steps)).sum := by simp [Nat.add_assoc]
      rw [hsum] at heq
      exact ⟨e, he, heq⟩) R hR
  have hlen : (LinearSys.step_krylovWindowSteps (LinearSys.step_krylovRows C W)
      (LinearSys.step_krylovRowMag (LinearSys.step_krylovRows C W) s)
      (LinearSys.step_krylovRowMag (LinearSys.step_krylovRows C W) g)
      (LinearSys.step_krylovTable fun r => mulUp (rows r) W.err) s D rD nD F Lw
      (fun l => if l.val = 0 then FloatOps.one else FloatOps.zero) FloatOps.zero ++ R).length =
        rem + 1 := by
    rw [List.length_append, hst.1, hrest.1]; omega
  refine ⟨hlen, fun j hj => ?_⟩
  by_cases hjl : j < Lw
  · rw [List.getElem_append_left (by rw [hst.1]; exact hjl)]
    have := hst.2 j (by rw [hst.1]; exact hjl)
    simpa using this
  · -- a step after the first window: it was used up, so it ended at `o' + steps`
    have hfull : Lw = W.steps := by rw [hlen] at hj; omega
    rw [List.getElem_append_right (by rw [hst.1]; omega)]
    have := hrest.2 (j - Lw) (by rw [hrest.1]; rw [hlen] at hj; omega)
    rw [show o' + W.steps + (j - Lw) = o' + j by omega] at this
    simpa [hst.1] using this

/-- `w ᵥ* e^{T A'} = e^{T A} w`. -/
private theorem LinearSys.aux_vecMul_exp_transpose (A : Mat 𝕋 n n) (w : Vec ℝ n) (T : ℝ) :
    w ᵥ* exp (T • toRealMat (fun i j => A j i)) = exp (T • toRealMat A) *ᵥ w := by
  have hT : toRealMat (fun i j => A j i) = (toRealMat A)ᵀ := by ext i j; rfl
  rw [hT, ← Matrix.transpose_smul, Matrix.exp_transpose, Matrix.vecMul_transpose]

/-- The steps of one vector: `N` records, each holding its step. -/
private theorem LinearSys.aux_vector (p q : ℕ) (hq : 1 ≤ q) (εb : 𝕋) (A : Mat 𝕋 n n)
    (C : Mat 𝕋 o n) (rows : Vec 𝕋 o) (hrows : ∀ r, ‖fun i => toReal (C r i)‖₂ ≤ toReal (rows r))
    (cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)) {Δt : 𝕋} (hΔt : 0 < toReal Δt) (N : ℕ)
    (v : Vec 𝕋 n) (plan : List (ℕ × ℕ)) : -- --- CONCL ---
    ∀ L, LinearSys.step_krylovVector p q εb A C rows cert Δt N v plan = some L → L.length = N ∧
      ∀ j (hj : j < L.length), LinearSys.aux_Holds C (toRealMat A) (toRealVec v) (toReal Δt) j
        L[j] := by -- --- PROOF ---
  intro L hL
  unfold LinearSys.step_krylovVector at hL
  split_ifs at hL with hz
  · -- a zero vector: nothing at every step
    simp only [Option.some.injEq] at hL
    subst hL
    have hv : toRealVec v = 0 := funext fun i => by
      have h := List.all_eq_true.mp hz i (List.mem_finRange i)
      rw [Bool.and_eq_true] at h
      have ha := toReal_le_of_le h.1
      have hb := toReal_le_of_le h.2
      rw [toReal_zero] at ha hb
      exact le_antisymm ha hb
    refine ⟨List.length_replicate, fun j hj => ?_⟩
    rw [List.getElem_replicate]
    have h0 : (0 : Vec ℝ o) ∈ (⟨fun _ => FloatOps.zero, fun _ => FloatOps.zero⟩ :
        Interval (Vec 𝕋 o)).toSet := by
      rw [Interval.mem_vec_iff]; intro r; simp [toReal_zero]
    refine ⟨0, 0, h0, h0, fun t _ _ => ⟨0, 0, 0, 0, fun r => by simp [LinearSys.step_krylovZeroStep,
      toReal_zero], fun r => by simp [LinearSys.step_krylovZeroStep, toReal_zero], h0,
      fun r => by simp [LinearSys.step_krylovZeroStep, toReal_zero], by simp [hv]⟩,
      0, 0, fun r => by simp [LinearSys.step_krylovZeroStep, toReal_zero],
      fun r => by simp [LinearSys.step_krylovZeroStep, toReal_zero], by simp [hv]⟩
  · -- the windows on `A`, built and proved by the verification's own
    rcases hws : LinearSys.verifyKrylovWindowsFloat p q εb (fun i j => A j i) v Δt plan cert
      with _ | ws
    · rw [hws] at hL; cases hL
    rw [hws] at hL
    simp only [Option.bind_some] at hL
    have hsound := LinearSys.verifyKrylovWindowsFloat_sound p q hq εb (fun i j => A j i) v Δt plan
      cert ws (Option.mem_def.mpr hws)
    refine LinearSys.aux_track C rows hrows (toRealMat A) (toRealVec v) hΔt ws 0 N
      (fun q' hq' τ h0 h1 => ?_) L hL |>.imp id fun h j hj => by simpa using h j hj
    obtain ⟨e, he, heq⟩ := hsound q' hq' τ h0 h1
    refine ⟨e, he, ?_⟩
    rw [LinearSys.aux_vecMul_exp_transpose] at heq
    simpa using heq

/-- A homogeneous end set holds `a + Σ β_i a_i` for `a`'s in the boxes. -/
private theorem LinearSys.aux_end (rc : LinearSys.KrylovTrackStep 𝕋 o)
    (rg : Fin h → LinearSys.KrylovTrackStep 𝕋 o)
    (box : LinearSys.KrylovTrackStep 𝕋 o → Interval (Vec 𝕋 o)) {a : Vec ℝ o}
    {ag : Fin h → Vec ℝ o} (ha : a ∈ (box rc).toSet) (hag : ∀ i, ag i ∈ (box (rg i)).toSet)
    {β : Fin h → ℝ} (hβ : ∀ i, |β i| ≤ 1) : -- --- CONCL ---
    a + ∑ i, β i • ag i ∈ (LinearSys.step_krylovEnd rc rg box).toSet := by -- --- PROOF ---
  -- a real zonotope inside `ofEntryBounds`
  have hz : a + ∑ i, β i • ag i ∈
      (⟨h, a, ag⟩ : CORALean.Real.Zonotope (Vec ℝ o)).toSet + (⟨fun _ => FloatOps.zero,
        fun _ => FloatOps.zero⟩ : Interval (Vec 𝕋 o)).toSet := by
    refine ⟨_, ⟨β, hβ, rfl⟩, 0, ?_, add_zero _⟩
    rw [Interval.mem_vec_iff]; intro r; simp [toReal_zero]
  exact Zonotope.ofEntryBounds_outer (⟨h, a, ag⟩ : CORALean.Real.Zonotope (Vec ℝ o)) _
    (fun r => (Interval.mem_vec_iff.mp ha) r) (fun r i => (Interval.mem_vec_iff.mp (hag i)) r) hz

/-- The input set `B (c_U + G_U [-1, 1]^u)`. -/
private def LinearSys.aux_U (B : Mat 𝕋 n m) (cU : Vec 𝕋 m) (GU : Mat 𝕋 m u) : Set (Vec ℝ n) :=
  (fun γ => toRealMat B *ᵥ (toRealVec cU + toRealMat GU *ᵥ γ)) '' Set.Icc (-1) 1

/-- The input set is bounded. -/
private theorem LinearSys.aux_U_bdd (B : Mat 𝕋 n m) (cU : Vec 𝕋 m) (GU : Mat 𝕋 m u) :
    Bornology.IsBounded (LinearSys.aux_U B cU GU) := by
  refine (isCompact_Icc.image ?_).isBounded
  fun_prop

/-- The integrand's sums `I` from below over the `j` steps so far. -/
private def LinearSys.aux_loInv (A : Mat ℝ n n) (C : Mat 𝕋 o n) (U : Set (Vec ℝ n)) (Δ : ℝ)
    (j : ℕ) (I : Vec 𝕋 o) : Prop :=
  ∃ J : ℕ → Vec ℝ o, (∀ i < j, ∀ σ : ℝ, (i : ℝ) * Δ ≤ σ → σ ≤ ((i : ℝ) + 1) * Δ → ∀ x ∈ U,
    ∀ r, J i r ≤ (toRealMat C *ᵥ (exp (σ • A) *ᵥ x)) r) ∧
    ∀ r, toReal (I r) ≤ ∑ i ∈ Finset.range j, Δ * J i r

/-- The integrand's sums `I` from above over the `j` steps so far. -/
private def LinearSys.aux_upInv (A : Mat ℝ n n) (C : Mat 𝕋 o n) (U : Set (Vec ℝ n)) (Δ : ℝ)
    (j : ℕ) (I : Vec 𝕋 o) : Prop :=
  ∃ J : ℕ → Vec ℝ o, (∀ i < j, ∀ σ : ℝ, (i : ℝ) * Δ ≤ σ → σ ≤ ((i : ℝ) + 1) * Δ → ∀ x ∈ U,
    ∀ r, (toRealMat C *ᵥ (exp (σ • A) *ᵥ x)) r ≤ J i r) ∧
    ∀ r, ∑ i ∈ Finset.range j, Δ * J i r ≤ toReal (I r)

/-- The pair of sets of step `j` holds every output of its times, the first at its end. -/
private def LinearSys.aux_Claim (sys : LinearSys 𝕋 n) (B : Mat 𝕋 n m) (C : Mat 𝕋 o n)
    (c : Vec 𝕋 n) (G : Mat 𝕋 n h) (cU : Vec 𝕋 m) (GU : Mat 𝕋 m u) (Δ : ℝ) (j : ℕ)
    (Z : Zonotope (Vec 𝕋 o) × Zonotope (Vec 𝕋 o)) : Prop :=
  ∀ t : ℝ, (j : ℝ) * Δ ≤ t → t ≤ ((j : ℝ) + 1) * Δ → ∀ β : Fin h → ℝ, (∀ i, |β i| ≤ 1) →
    ∀ y ∈ sys.inputReach (S := ExactSet) (LinearSys.aux_U B cU GU) t,
      toRealMat C *ᵥ (exp (t • toRealMat sys.A) *ᵥ (toRealVec c + toRealMat G *ᵥ β) + y)
        ∈ Z.2.toSet ∧
      (t = ((j : ℝ) + 1) * Δ → toRealMat C *ᵥ (exp (t • toRealMat sys.A) *ᵥ
        (toRealVec c + toRealMat G *ᵥ β) + y) ∈ Z.1.toSet)

/-- An input column's outputs on its step lie in its term's box. -/
private theorem LinearSys.aux_term (C : Mat 𝕋 o n) (A : Mat ℝ n n) (v : Vec ℝ n) {Δ : ℝ}
    (hΔ : 0 < Δ) {j : ℕ} {R : LinearSys.KrylovTrackStep 𝕋 o} (hR : LinearSys.aux_Holds C A v Δ j R)
    {σ : ℝ} (h1 : (j : ℝ) * Δ ≤ σ) (h2 : σ ≤ ((j : ℝ) + 1) * Δ) (r : Fin o) : -- --- CONCL ---
    toReal ((LinearSys.step_krylovTerm R).inf r) ≤ (toRealMat C *ᵥ (exp (σ • A) *ᵥ v)) r ∧
      (toRealMat C *ᵥ (exp (σ • A) *ᵥ v)) r ≤
        toReal ((LinearSys.step_krylovTerm R).sup r) := by -- --- PROOF ---
  obtain ⟨a, b, ha, hb, ht, -⟩ := hR
  obtain ⟨δs, δe, κ, ε, hδs, hδe, hκ, hε, heq⟩ := ht σ h1 h2
  set θ := (σ - j * Δ) / Δ with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hΔ.le
  have hθ1 : θ ≤ 1 := (div_le_one hΔ).mpr (by linarith)
  have hv : (toRealMat C *ᵥ (exp (σ • A) *ᵥ v)) r =
      (1 - θ) * (a r + δs r) + θ * (b r + δe r) + κ r + ε r := by
    rw [heq]; simp; ring
  rw [hv]
  -- the convex combination of the ends lies between the ends' widened bounds
  have ha' := (Interval.mem_vec_iff.mp ha) r
  have hb' := (Interval.mem_vec_iff.mp hb) r
  have hκ' := (Interval.mem_vec_iff.mp hκ) r
  have hs := abs_le.mp (hδs r)
  have he := abs_le.mp (hδe r)
  have hε' := abs_le.mp (hε r)
  set lo := min (toReal (R.start.inf r) - toReal (R.startErr r))
    (toReal (R.stop.inf r) - toReal (R.stopErr r))
  set hi := max (toReal (R.start.sup r) + toReal (R.startErr r))
    (toReal (R.stop.sup r) + toReal (R.stopErr r))
  have hlo : lo ≤ (1 - θ) * (a r + δs r) + θ * (b r + δe r) := by
    have e0 : lo ≤ a r + δs r := le_trans (min_le_left _ _) (by linarith)
    have e1 : lo ≤ b r + δe r := le_trans (min_le_right _ _) (by linarith)
    have := mul_le_mul_of_nonneg_left e0 (by linarith : (0 : ℝ) ≤ 1 - θ)
    have := mul_le_mul_of_nonneg_left e1 hθ0
    linarith
  -- and from above
  have hhi : (1 - θ) * (a r + δs r) + θ * (b r + δe r) ≤ hi := by
    have e0 : a r + δs r ≤ hi := le_trans (by linarith) (le_max_left _ _)
    have e1 : b r + δe r ≤ hi := le_trans (by linarith) (le_max_right _ _)
    have := mul_le_mul_of_nonneg_left e0 (by linarith : (0 : ℝ) ≤ 1 - θ)
    have := mul_le_mul_of_nonneg_left e1 hθ0
    linarith
  -- the term's box rounds those bounds outward
  constructor
  · simp only [LinearSys.step_krylovTerm]
    have h1 := subDown_le_sub (addDown (minimum (subDown (R.start.inf r) (R.startErr r))
      (subDown (R.stop.inf r) (R.stopErr r))) (R.curv.inf r)) (R.err r)
    have h2 := addDown_le_add (minimum (subDown (R.start.inf r) (R.startErr r))
      (subDown (R.stop.inf r) (R.stopErr r))) (R.curv.inf r)
    have h3 := subDown_le_sub (R.start.inf r) (R.startErr r)
    have h4 := subDown_le_sub (R.stop.inf r) (R.stopErr r)
    rw [toReal_minimum] at h2
    have h5 : min (toReal (subDown (R.start.inf r) (R.startErr r)))
        (toReal (subDown (R.stop.inf r) (R.stopErr r))) ≤ lo := min_le_min h3 h4
    linarith
  -- the upper bound, rounded up
  · simp only [LinearSys.step_krylovTerm]
    have h1 := add_le_addUp (addUp (maximum (addUp (R.start.sup r) (R.startErr r))
      (addUp (R.stop.sup r) (R.stopErr r))) (R.curv.sup r)) (R.err r)
    have h2 := add_le_addUp (maximum (addUp (R.start.sup r) (R.startErr r))
      (addUp (R.stop.sup r) (R.stopErr r))) (R.curv.sup r)
    have h3 := add_le_addUp (R.start.sup r) (R.startErr r)
    have h4 := add_le_addUp (R.stop.sup r) (R.stopErr r)
    rw [toReal_maximum] at h2
    have h5 : hi ≤ max (toReal (addUp (R.start.sup r) (R.startErr r)))
        (toReal (addUp (R.stop.sup r) (R.stopErr r))) := max_le_max h3 h4
    linarith

/-- A matrix times a vector is the sum of its columns, weighted. -/
private theorem LinearSys.aux_mulVec_cols {r k : ℕ} (M : Mat 𝕋 r k) (w : Vec ℝ k) :
    toRealMat M *ᵥ w = ∑ l, w l • (fun i => toReal (M i l)) := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_apply, mul_comm, toRealMat]

/-- `C e^{σA} M w` as the columns of `M`, weighted by `w`. -/
private theorem LinearSys.aux_outputs_cols {k : ℕ} (C : Mat 𝕋 o n) (E : Mat ℝ n n)
    (M : Mat 𝕋 n k) (w : Vec ℝ k) (i : Fin o) :
    (toRealMat C *ᵥ (E *ᵥ (toRealMat M *ᵥ w))) i =
      ∑ l, w l * (toRealMat C *ᵥ (E *ᵥ fun i => toReal (M i l))) i := by
  rw [LinearSys.aux_mulVec_cols M w, Matrix.mulVec_sum, Matrix.mulVec_sum, Finset.sum_apply]
  simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- The integrand over step `j`: every output of `e^{σA} u`, `u` in the input set, lies within
the sums of the columns' boxes `T` times `[c_U - ρ_U, c_U + ρ_U]`. -/
private theorem LinearSys.aux_integrand (A : Mat ℝ n n) (B : Mat 𝕋 n m) (C : Mat 𝕋 o n)
    (cU : Vec 𝕋 m) (GU : Mat 𝕋 m u) (ρU : Vec 𝕋 m)
    (hρU : ∀ l, ∑ k, |toReal (GU l k)| ≤ toReal (ρU l)) {σ : ℝ} {T : Fin m → Interval (Vec 𝕋 o)}
    (hT : ∀ l r,
      toReal ((T l).inf r) ≤ (toRealMat C *ᵥ (exp (σ • A) *ᵥ fun i => toReal (B i l))) r ∧
      (toRealMat C *ᵥ (exp (σ • A) *ᵥ fun i => toReal (B i l))) r ≤
        toReal ((T l).sup r)) : -- --- CONCL ---
    ∀ x ∈ LinearSys.aux_U B cU GU, ∀ r,
      toReal (sumDown fun l => subDown (Interval.mulLo ((T l).inf r) ((T l).sup r) (cU l) (cU l))
        (mulUp (LinearSys.step_krylovMagnitude (T l) r) (ρU l))) ≤
        (toRealMat C *ᵥ (exp (σ • A) *ᵥ x)) r ∧
      (toRealMat C *ᵥ (exp (σ • A) *ᵥ x)) r ≤
      toReal (sumUp fun l => addUp (Interval.mulHi ((T l).inf r) ((T l).sup r) (cU l) (cU l))
        (mulUp (LinearSys.step_krylovMagnitude (T l) r) (ρU l))) := by -- --- PROOF ---
  rintro x ⟨γ, hγ, rfl⟩ r
  rw [LinearSys.aux_outputs_cols]
  set w : Vec ℝ m := toRealVec cU + toRealMat GU *ᵥ γ with hw
  -- each column: its box, times `w_l ∈ c_U,l ± ρ_U,l`
  have hcol : ∀ l, toReal (subDown (Interval.mulLo ((T l).inf r) ((T l).sup r) (cU l) (cU l))
        (mulUp (LinearSys.step_krylovMagnitude (T l) r) (ρU l))) ≤
        w l * (toRealMat C *ᵥ (exp (σ • A) *ᵥ fun i => toReal (B i l))) r ∧
      w l * (toRealMat C *ᵥ (exp (σ • A) *ᵥ fun i => toReal (B i l))) r ≤
        toReal (addUp (Interval.mulHi ((T l).inf r) ((T l).sup r) (cU l) (cU l))
          (mulUp (LinearSys.step_krylovMagnitude (T l) r) (ρU l))) := by
    intro l
    set V := (toRealMat C *ᵥ (exp (σ • A) *ᵥ fun i => toReal (B i l))) r
    set M := LinearSys.step_krylovMagnitude (T l) r
    have hV := hT l r
    have hc := Interval.mul_between_corners hV.1 hV.2 (le_refl (toReal (cU l)))
      (le_refl (toReal (cU l)))
    have hmag : |V| ≤ toReal M := LinearSys.aux_magnitude (T l) r hV
    -- the generators' part of the input is within `ρ_U`
    have hgam : |(toRealMat GU *ᵥ γ) l| ≤ toReal (ρU l) := by
      refine le_trans ?_ (hρU l)
      calc |(toRealMat GU *ᵥ γ) l| = |∑ k, toReal (GU l k) * γ k| := rfl
        _ ≤ ∑ k, |toReal (GU l k) * γ k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k, |toReal (GU l k)| := Finset.sum_le_sum fun k _ => by
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _)
              (abs_le.mpr ⟨(hγ.1 k), (hγ.2 k)⟩)
    -- so the deviation from `V c_U` is within `M ρ_U`, rounded up
    have hdev : |V * (toRealMat GU *ᵥ γ) l| ≤ toReal M * toReal (ρU l) := by
      rw [abs_mul]
      exact mul_le_mul hmag hgam (abs_nonneg _) (le_trans (abs_nonneg _) hmag)
    have hm := mul_le_mulUp M (ρU l)
    have hsplit : w l * V = V * toReal (cU l) + V * (toRealMat GU *ᵥ γ) l := by
      rw [hw]; simp only [Pi.add_apply, toRealVec]; ring
    rw [hsplit]
    have hd := abs_le.mp hdev
    -- the column's bounds, rounded outward
    constructor
    · have := subDown_le_sub (Interval.mulLo ((T l).inf r) ((T l).sup r) (cU l) (cU l))
        (mulUp M (ρU l))
      linarith [hc.1]
    · have := add_le_addUp (Interval.mulHi ((T l).inf r) ((T l).sup r) (cU l) (cU l))
        (mulUp M (ρU l))
      linarith [hc.2]
  exact ⟨le_trans (sumDown_le_sum _) (Finset.sum_le_sum fun l _ => (hcol l).1),
    le_trans (Finset.sum_le_sum fun l _ => (hcol l).2) (sum_le_sumUp _)⟩

/-- The input's solution at a time of step `j` lies in the sums so far plus the step up to it,
and the sums move on by `Δt J`. -/
private theorem LinearSys.aux_input (sys : LinearSys 𝕋 n) (B : Mat 𝕋 n m) (C : Mat 𝕋 o n)
    (cU : Vec 𝕋 m) (GU : Mat 𝕋 m u) {Δt : 𝕋} (hΔt : 0 < toReal Δt) {j : ℕ} {Ilo Ihi : Vec 𝕋 o}
    (hlo : LinearSys.aux_loInv (toRealMat sys.A) C (LinearSys.aux_U B cU GU) (toReal Δt) j Ilo)
    (hhi : LinearSys.aux_upInv (toRealMat sys.A) C (LinearSys.aux_U B cU GU) (toReal Δt) j Ihi)
    {Jlo Jhi : Vec 𝕋 o}
    (hJ : ∀ σ : ℝ, (j : ℝ) * toReal Δt ≤ σ → σ ≤ ((j : ℝ) + 1) * toReal Δt →
      ∀ x ∈ LinearSys.aux_U B cU GU, ∀ r, toReal (Jlo r) ≤
        (toRealMat C *ᵥ (exp (σ • toRealMat sys.A) *ᵥ x)) r ∧
        (toRealMat C *ᵥ (exp (σ • toRealMat sys.A) *ᵥ x)) r ≤ toReal (Jhi r)) : -- --- CONCL ---
    (∀ t : ℝ, (j : ℝ) * toReal Δt ≤ t → t ≤ ((j : ℝ) + 1) * toReal Δt →
      ∀ y ∈ sys.inputReach (S := ExactSet) (LinearSys.aux_U B cU GU) t, ∀ r,
        toReal (addDown (Ilo r) (mulDown Δt (minimum (Jlo r) zero))) ≤ (toRealMat C *ᵥ y) r ∧
        (toRealMat C *ᵥ y) r ≤ toReal (addUp (Ihi r) (mulUp Δt (maximum (Jhi r) zero)))) ∧
    LinearSys.aux_loInv (toRealMat sys.A) C (LinearSys.aux_U B cU GU) (toReal Δt) (j + 1)
      (LinearSys.step_krylovTable fun r => addDown (Ilo r) (mulDown Δt (Jlo r))) ∧
    LinearSys.aux_upInv (toRealMat sys.A) C (LinearSys.aux_U B cU GU) (toReal Δt) (j + 1)
      (LinearSys.step_krylovTable fun r => addUp (Ihi r) (mulUp Δt (Jhi r))) := by -- --- PROOF ---
  obtain ⟨Jl, hJl, hsl⟩ := hlo
  obtain ⟨Jh, hJh, hsh⟩ := hhi
  set Δ := toReal Δt with hΔ
  -- the bounds of every step up to `j`
  set Jl' : ℕ → Vec ℝ o := fun i => if i < j then Jl i else fun r => toReal (Jlo r) with hJl'
  set Jh' : ℕ → Vec ℝ o := fun i => if i < j then Jh i else fun r => toReal (Jhi r) with hJh'
  have hl' : ∀ i ≤ j, ∀ σ : ℝ, (i : ℝ) * Δ ≤ σ → σ ≤ ((i : ℝ) + 1) * Δ →
      ∀ x ∈ LinearSys.aux_U B cU GU, ∀ r,
        Jl' i r ≤ (toRealMat C *ᵥ (exp (σ • toRealMat sys.A) *ᵥ x)) r := by
    intro i hi σ h1 h2 x hx r
    rcases lt_or_eq_of_le hi with hlt | rfl
    · simp only [hJl', if_pos hlt]; exact hJl i hlt σ h1 h2 x hx r
    · simp only [hJl', lt_irrefl, if_false]; exact (hJ σ h1 h2 x hx r).1
  have hh' : ∀ i ≤ j, ∀ σ : ℝ, (i : ℝ) * Δ ≤ σ → σ ≤ ((i : ℝ) + 1) * Δ →
      ∀ x ∈ LinearSys.aux_U B cU GU, ∀ r,
        (toRealMat C *ᵥ (exp (σ • toRealMat sys.A) *ᵥ x)) r ≤ Jh' i r := by
    intro i hi σ h1 h2 x hx r
    rcases lt_or_eq_of_le hi with hlt | rfl
    · simp only [hJh', if_pos hlt]; exact hJh i hlt σ h1 h2 x hx r
    · simp only [hJh', lt_irrefl, if_false]; exact (hJ σ h1 h2 x hx r).2
  -- the sums before `j` are unchanged, and step `j`'s bound is the new one
  have hsuml : ∀ r, ∑ i ∈ Finset.range j, Δ * Jl' i r = ∑ i ∈ Finset.range j, Δ * Jl i r :=
    fun r => Finset.sum_congr rfl fun i hi => by simp [hJl', Finset.mem_range.mp hi]
  have hsumh : ∀ r, ∑ i ∈ Finset.range j, Δ * Jh' i r = ∑ i ∈ Finset.range j, Δ * Jh i r :=
    fun r => Finset.sum_congr rfl fun i hi => by simp [hJh', Finset.mem_range.mp hi]
  have hl'j : ∀ r, Jl' j r = toReal (Jlo r) := fun r => by simp [hJl']
  have hh'j : ∀ r, Jh' j r = toReal (Jhi r) := fun r => by simp [hJh']
  refine ⟨fun t h1 h2 y hy r => ⟨?_, ?_⟩, ⟨Jl', fun i hi => hl' i (Nat.lt_succ_iff.mp hi),
    fun r => ?_⟩, ⟨Jh', fun i hi => hh' i (Nat.lt_succ_iff.mp hi), fun r => ?_⟩⟩
  · -- from below: the bound of `-C_r`
    have h := LinearSys.dotProduct_le_of_mem_inputReach sys (LinearSys.aux_U_bdd B cU GU)
      (-(fun k => toReal (C r k))) hΔt.le h1 h2 (fun i => -Jl' i r)
      (fun i hi σ s1 s2 x hx => by
        rw [neg_dotProduct, neg_le_neg_iff]; exact hl' i hi σ s1 s2 x hx r) y hy
    rw [neg_dotProduct, hl'j] at h
    -- the bound's sum and its last step, rounded down
    have hs : ∑ i ∈ Finset.range j, Δ * -Jl' i r = -∑ i ∈ Finset.range j, Δ * Jl i r := by
      rw [← hsuml r, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs] at h
    have hm : max (-toReal (Jlo r)) 0 = -min (toReal (Jlo r)) 0 := by
      rw [← neg_zero, max_neg_neg, neg_zero]
    rw [hm] at h
    -- the stored sums and the step's part, rounded down
    have e1 := addDown_le_add (Ilo r) (mulDown Δt (minimum (Jlo r) zero))
    have e2 := mulDown_le_mul Δt (minimum (Jlo r) zero)
    rw [toReal_minimum, toReal_zero] at e2
    have e3 := hsl r
    change -((fun k => toReal (C r k)) ⬝ᵥ y) ≤ _ at h
    show toReal _ ≤ (fun k => toReal (C r k)) ⬝ᵥ y
    nlinarith
  -- from above: the bound of `C_r`
  · have h := LinearSys.dotProduct_le_of_mem_inputReach sys (LinearSys.aux_U_bdd B cU GU)
      (fun k => toReal (C r k)) hΔt.le h1 h2 (fun i => Jh' i r)
      (fun i hi σ s1 s2 x hx => hh' i hi σ s1 s2 x hx r) y hy
    rw [hsumh, hh'j] at h
    have e1 := add_le_addUp (Ihi r) (mulUp Δt (maximum (Jhi r) zero))
    have e2 := mul_le_mulUp Δt (maximum (Jhi r) zero)
    rw [toReal_maximum, toReal_zero] at e2
    have e3 := hsh r
    show (fun k => toReal (C r k)) ⬝ᵥ y ≤ _
    linarith
  · rw [LinearSys.aux_table, Finset.sum_range_succ, hsuml, hl'j]
    have e1 := addDown_le_add (Ilo r) (mulDown Δt (Jlo r))
    have e2 := mulDown_le_mul Δt (Jlo r)
    linarith [hsl r]
  · rw [LinearSys.aux_table, Finset.sum_range_succ, hsumh, hh'j]
    have e1 := add_le_addUp (Ihi r) (mulUp Δt (Jhi r))
    have e2 := mul_le_mulUp Δt (Jhi r)
    linarith [hsh r]

/-- The errors of the center and of the generators, the latter by `β`, are within their summed
radii. -/
private theorem LinearSys.aux_errSum (rc : LinearSys.KrylovTrackStep 𝕋 o)
    (rg : Fin h → LinearSys.KrylovTrackStep 𝕋 o)
    (errOf : LinearSys.KrylovTrackStep 𝕋 o → Vec 𝕋 o) {ε : Vec ℝ o} {εg : Fin h → Vec ℝ o}
    (hε : ∀ r, |ε r| ≤ toReal (errOf rc r)) (hεg : ∀ i r, |εg i r| ≤ toReal (errOf (rg i) r))
    {β : Fin h → ℝ} (hβ : ∀ i, |β i| ≤ 1) (r : Fin o) : -- --- CONCL ---
    |ε r + ∑ i, β i * εg i r| ≤
      toReal (LinearSys.step_krylovErrSum rc rg errOf r) := by -- --- PROOF ---
  rw [LinearSys.step_krylovErrSum, LinearSys.aux_table]
  refine le_trans (abs_add_le _ _) (le_trans (add_le_add (hε r) (le_trans
    (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_))) (le_trans
      (add_le_add le_rfl (sum_le_sumUp _)) (add_le_addUp _ _)))
  rw [abs_mul]
  exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (hβ i)) (hεg i r)

/-- A convex combination of two errors is within the larger radius. -/
private theorem LinearSys.aux_errMax {x y θ : ℝ} {a b : 𝕋} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hx : |x| ≤ toReal a) (hy : |y| ≤ toReal b) : -- --- CONCL ---
    |(1 - θ) * x + θ * y| ≤ toReal (maximum a b) := by -- --- PROOF ---
  rw [toReal_maximum]
  have ha := le_trans hx (le_max_left _ (toReal b))
  have hb := le_trans hy (le_max_right (toReal a) _)
  rw [abs_le] at ha hb ⊢
  constructor <;> nlinarith

/-- Step `j`'s sets hold its outputs, and the input's sums move on to `j + 1`. -/
private theorem LinearSys.aux_sets (sys : LinearSys 𝕋 n) (B : Mat 𝕋 n m) (C : Mat 𝕋 o n)
    (c : Vec 𝕋 n) (G : Mat 𝕋 n h) (cU : Vec 𝕋 m) (GU : Mat 𝕋 m u) (ρU : Vec 𝕋 m)
    (hρU : ∀ l, ∑ k, |toReal (GU l k)| ≤ toReal (ρU l)) {Δt : 𝕋} (hΔt : 0 < toReal Δt)
    (ρ j : ℕ) {rc : LinearSys.KrylovTrackStep 𝕋 o} {rg : Fin h → LinearSys.KrylovTrackStep 𝕋 o}
    {rb : Fin m → LinearSys.KrylovTrackStep 𝕋 o}
    (hc : LinearSys.aux_Holds C (toRealMat sys.A) (toRealVec c) (toReal Δt) j rc)
    (hg : ∀ i, LinearSys.aux_Holds C (toRealMat sys.A) (fun r => toReal (G r i)) (toReal Δt) j
      (rg i))
    (hb : ∀ l, LinearSys.aux_Holds C (toRealMat sys.A) (fun r => toReal (B r l)) (toReal Δt) j
      (rb l))
    {Ilo Ihi : Vec 𝕋 o}
    (hlo : LinearSys.aux_loInv (toRealMat sys.A) C (LinearSys.aux_U B cU GU) (toReal Δt) j Ilo)
    (hhi : LinearSys.aux_upInv (toRealMat sys.A) C (LinearSys.aux_U B cU GU) (toReal Δt) j
      Ihi) : -- --- CONCL ---
    LinearSys.aux_Claim sys B C c G cU GU (toReal Δt) j
        (LinearSys.step_krylovSets cU ρU Δt ρ rc rg rb Ilo Ihi).1 ∧
      LinearSys.aux_loInv (toRealMat sys.A) C (LinearSys.aux_U B cU GU) (toReal Δt) (j + 1)
        (LinearSys.step_krylovSets cU ρU Δt ρ rc rg rb Ilo Ihi).2.inf ∧
      LinearSys.aux_upInv (toRealMat sys.A) C (LinearSys.aux_U B cU GU) (toReal Δt) (j + 1)
        (LinearSys.step_krylovSets cU ρU Δt ρ rc rg rb Ilo Ihi).2.sup := by -- --- PROOF ---
  -- the integrand's box of the step, and the input's solution
  obtain ⟨Jlo, hJlo⟩ : ∃ J : Vec 𝕋 o, J = fun r => sumDown fun l =>
      subDown (Interval.mulLo ((LinearSys.step_krylovTerm (rb l)).inf r)
        ((LinearSys.step_krylovTerm (rb l)).sup r) (cU l) (cU l))
        (mulUp (LinearSys.step_krylovMagnitude (LinearSys.step_krylovTerm (rb l)) r) (ρU l)) :=
    ⟨_, rfl⟩
  obtain ⟨Jhi, hJhi⟩ : ∃ J : Vec 𝕋 o, J = fun r => sumUp fun l =>
      addUp (Interval.mulHi ((LinearSys.step_krylovTerm (rb l)).inf r)
        ((LinearSys.step_krylovTerm (rb l)).sup r) (cU l) (cU l))
        (mulUp (LinearSys.step_krylovMagnitude (LinearSys.step_krylovTerm (rb l)) r) (ρU l)) :=
    ⟨_, rfl⟩
  have hJ : ∀ σ : ℝ, (j : ℝ) * toReal Δt ≤ σ → σ ≤ ((j : ℝ) + 1) * toReal Δt →
      ∀ x ∈ LinearSys.aux_U B cU GU, ∀ r, toReal (Jlo r) ≤
        (toRealMat C *ᵥ (exp (σ • toRealMat sys.A) *ᵥ x)) r ∧
        (toRealMat C *ᵥ (exp (σ • toRealMat sys.A) *ᵥ x)) r ≤ toReal (Jhi r) := by
    intro σ h1 h2 x hx r
    rw [hJlo, hJhi]
    exact LinearSys.aux_integrand (toRealMat sys.A) B C cU GU ρU hρU
      (T := fun l => LinearSys.step_krylovTerm (rb l))
      (fun l => LinearSys.aux_term C _ _ hΔt (hb l) h1 h2) x hx r
  obtain ⟨hin, hlo', hhi'⟩ := LinearSys.aux_input sys B C cU GU hΔt hlo hhi hJ
  -- the step's sets, spelt out
  obtain ⟨κs, hκs⟩ : ∃ k : Vec 𝕋 o, k = LinearSys.step_krylovErrSum rc rg (·.err) := ⟨_, rfl⟩
  obtain ⟨ρs, hρs⟩ : ∃ k : Vec 𝕋 o, k = LinearSys.step_krylovErrSum rc rg (·.startErr) := ⟨_, rfl⟩
  obtain ⟨ρe, hρe⟩ : ∃ k : Vec 𝕋 o, k = LinearSys.step_krylovErrSum rc rg (·.stopErr) := ⟨_, rfl⟩
  obtain ⟨tp, htp⟩ : ∃ I : Interval (Vec 𝕋 o), I =
      ⟨fun r => subDown (addDown (Ilo r) (mulDown Δt (minimum (Jlo r) zero)))
          (addUp (κs r) (ρe r)),
        fun r => addUp (addUp (Ihi r) (mulUp Δt (maximum (Jhi r) zero)))
          (addUp (κs r) (ρe r))⟩ := ⟨_, rfl⟩
  obtain ⟨ti, hti⟩ : ∃ I : Interval (Vec 𝕋 o), I =
      ⟨fun r => addDown (subDown (addDown (Ilo r) (mulDown Δt (minimum (Jlo r) zero)))
          (addUp (κs r) (maximum (ρs r) (ρe r)))) (subDown (rc.curv.inf r)
          (sumUp fun i => LinearSys.step_krylovMagnitude (rg i).curv r)),
        fun r => addUp (addUp (addUp (Ihi r) (mulUp Δt (maximum (Jhi r) zero)))
          (addUp (κs r) (maximum (ρs r) (ρe r)))) (addUp (rc.curv.sup r)
          (sumUp fun i => LinearSys.step_krylovMagnitude (rg i).curv r))⟩ := ⟨_, rfl⟩
  -- the step's two sets and the moved sums
  have hres : LinearSys.step_krylovSets cU ρU Δt ρ rc rg rb Ilo Ihi =
      ((Zonotope.reduceGirard ((LinearSys.step_krylovEnd rc rg (·.stop)).plus
          (Interval.zonotope tp)) ρ,
        Zonotope.reduceGirard (((LinearSys.step_krylovEnd rc rg (·.start)).linComb
          (LinearSys.step_krylovEnd rc rg (·.stop))).plus (Interval.zonotope ti)) ρ),
        ⟨fun r => addDown (Ilo r) (mulDown Δt (Jlo r)),
          fun r => addUp (Ihi r) (mulUp Δt (Jhi r))⟩) := by
    subst hJlo hJhi hκs hρs hρe htp hti
    simp only [LinearSys.step_krylovSets, Interval.materialise_eq]
  rw [LinearSys.aux_table] at hlo' hhi'
  rw [hres]
  refine ⟨fun t h1 h2 β hβ y hy => ?_, hlo', hhi'⟩
  -- the outputs as the center's, the generators' by `β`, and the input's
  set A := toRealMat sys.A with hA
  set Δ := toReal Δt with hΔ
  -- by linearity
  have hx : toRealMat C *ᵥ (exp (t • A) *ᵥ (toRealVec c + toRealMat G *ᵥ β) + y) =
      toRealMat C *ᵥ (exp (t • A) *ᵥ toRealVec c) +
        ∑ i, β i • (toRealMat C *ᵥ (exp (t • A) *ᵥ fun r => toReal (G r i))) +
        toRealMat C *ᵥ y := by
    rw [LinearSys.aux_mulVec_cols G β, mulVec_add, mulVec_add, mulVec_add, Matrix.mulVec_sum,
      Matrix.mulVec_sum]
    simp only [mulVec_smul]
  have hxr : ∀ r, (toRealMat C *ᵥ (exp (t • A) *ᵥ (toRealVec c + toRealMat G *ᵥ β) + y)) r =
      (toRealMat C *ᵥ (exp (t • A) *ᵥ toRealVec c)) r +
        ∑ i, β i * (toRealMat C *ᵥ (exp (t • A) *ᵥ fun r => toReal (G r i))) r +
        (toRealMat C *ᵥ y) r := fun r => by
    rw [hx]; simp [Finset.sum_apply]
  -- the vectors' ends, curvatures and errors
  have hU := hin t h1 h2 y hy
  obtain ⟨a, b, ha, hb', hct, hcp⟩ := hc
  choose ag bg hag hbg hgt hgp using hg
  set X := toRealMat C *ᵥ (exp (t • A) *ᵥ (toRealVec c + toRealMat G *ᵥ β) + y) with hX
  constructor
  · -- over the step: the two ends' combination, plus the curvature, the errors and the input
    obtain ⟨δs, δe, κ, ε, hδs, hδe, hκ, hε, heq⟩ := hct t h1 h2
    choose δsg δeg κg εg hδsg hδeg hκg hεg heqg using fun i => hgt i t h1 h2
    set θ := (t - j * Δ) / Δ with hθ
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hΔt.le
    have hθ1 : θ ≤ 1 := (div_le_one hΔt).mpr (by linarith)
    -- the two ends of the step without their errors, in the end zonotopes, and their combination
    set y1 := a + ∑ i, β i • ag i with hy1
    set y2 := b + ∑ i, β i • bg i with hy2
    have hy1m := LinearSys.aux_end rc rg (·.start) ha hag hβ
    have hy2m := LinearSys.aux_end rc rg (·.stop) hb' hbg hβ
    have hlc : (1 - θ) • y1 + θ • y2 ∈
        ((LinearSys.step_krylovEnd rc rg (·.start)).linComb
        (LinearSys.step_krylovEnd rc rg (·.stop))).toSet :=
      Zonotope.linComb_outer _ _ ⟨y1, hy1m, y2, hy2m, 1 - θ, ⟨by linarith, by linarith⟩,
        by rw [sub_sub_cancel]⟩
    -- what is left: curvature, both kinds of errors and input, in the time-interval box
    have hrest : X - ((1 - θ) • y1 + θ • y2) ∈ ti.toSet := by
      rw [Interval.mem_vec_iff]
      intro r
      have hcr : (toRealMat C *ᵥ (exp (t • A) *ᵥ toRealVec c)) r =
          (1 - θ) * (a r + δs r) + θ * (b r + δe r) + κ r + ε r := by
        rw [heq]; simp; ring
      have hgi : ∀ i, (toRealMat C *ᵥ (exp (t • A) *ᵥ fun r => toReal (G r i))) r =
          (1 - θ) * (ag i r + δsg i r) + θ * (bg i r + δeg i r) + κg i r + εg i r := fun i => by
        rw [heqg i]; simp; ring
      have hsum : ∑ i, β i * ((1 - θ) * (ag i r + δsg i r) + θ * (bg i r + δeg i r) + κg i r +
            εg i r) = (1 - θ) * (∑ i, β i * ag i r + ∑ i, β i * δsg i r) +
          θ * (∑ i, β i * bg i r + ∑ i, β i * δeg i r) + ∑ i, β i * κg i r +
          ∑ i, β i * εg i r := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      -- the rest, row by row
      have hval : (X - ((1 - θ) • y1 + θ • y2)) r =
          (κ r + ∑ i, β i * κg i r) + (ε r + ∑ i, β i * εg i r) + ((1 - θ) * (δs r +
            ∑ i, β i * δsg i r) + θ * (δe r + ∑ i, β i * δeg i r)) + (toRealMat C *ᵥ y) r := by
        have h1r : y1 r = a r + ∑ i, β i * ag i r := by simp [hy1, Finset.sum_apply]
        have h2r : y2 r = b r + ∑ i, β i * bg i r := by simp [hy2, Finset.sum_apply]
        rw [show (X - ((1 - θ) • y1 + θ • y2)) r = X r - ((1 - θ) * y1 r + θ * y2 r) from rfl,
          hxr r, hcr, h1r, h2r]
        simp_rw [hgi]
        rw [hsum]
        ring
      rw [hval]
      -- the bounds of the parts
      have hκ' := (Interval.mem_vec_iff.mp hκ) r
      have hκg : ∀ i, |β i * κg i r| ≤ toReal (LinearSys.step_krylovMagnitude (rg i).curv r) :=
        fun i => by
          rw [abs_mul]
          exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (hβ i))
            (LinearSys.aux_magnitude _ r ((Interval.mem_vec_iff.mp (hκg i)) r))
      -- the generators' curvatures by `β`, within their magnitudes
      have hK1 : -∑ i, toReal (LinearSys.step_krylovMagnitude (rg i).curv r) ≤
          ∑ i, β i * κg i r := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun i _ => (abs_le.mp (hκg i)).1
      have hK2 : ∑ i, β i * κg i r ≤ ∑ i, toReal (LinearSys.step_krylovMagnitude (rg i).curv r) :=
        Finset.sum_le_sum fun i _ => (abs_le.mp (hκg i)).2
      have hS := sum_le_sumUp fun i => LinearSys.step_krylovMagnitude (rg i).curv r
      have hE := abs_le.mp (hκs ▸ LinearSys.aux_errSum rc rg (·.err) hε hεg hβ r)
      -- the windows' and the iterates' errors, within their summed radii
      have hD := abs_le.mp (LinearSys.aux_errMax hθ0 hθ1
        (hρs ▸ LinearSys.aux_errSum rc rg (·.startErr) hδs hδsg hβ r)
        (hρe ▸ LinearSys.aux_errSum rc rg (·.stopErr) hδe hδeg hβ r))
      have hR := add_le_addUp (κs r) (maximum (ρs r) (ρe r))
      have hUr := hU r
      -- the box's bounds, rounded outward
      subst hti htp
      constructor
      · have e1 := addDown_le_add (subDown (addDown (Ilo r) (mulDown Δt (minimum (Jlo r) zero)))
          (addUp (κs r) (maximum (ρs r) (ρe r)))) (subDown (rc.curv.inf r) (sumUp fun i =>
            LinearSys.step_krylovMagnitude (rg i).curv r))
        have e2 := subDown_le_sub (addDown (Ilo r) (mulDown Δt (minimum (Jlo r) zero)))
          (addUp (κs r) (maximum (ρs r) (ρe r)))
        have e3 := subDown_le_sub (rc.curv.inf r) (sumUp fun i =>
          LinearSys.step_krylovMagnitude (rg i).curv r)
        exact le_trans e1 (by linarith)
        -- the upper end likewise
      · have e1 := add_le_addUp (addUp (addUp (Ihi r) (mulUp Δt (maximum (Jhi r) zero)))
          (addUp (κs r) (maximum (ρs r) (ρe r)))) (addUp (rc.curv.sup r) (sumUp fun i =>
            LinearSys.step_krylovMagnitude (rg i).curv r))
        have e2 := add_le_addUp (addUp (Ihi r) (mulUp Δt (maximum (Jhi r) zero)))
          (addUp (κs r) (maximum (ρs r) (ρe r)))
        have e3 := add_le_addUp (rc.curv.sup r) (sumUp fun i =>
          LinearSys.step_krylovMagnitude (rg i).curv r)
        exact le_trans (by linarith) e1
    have hsplit : X = ((1 - θ) • y1 + θ • y2) + (X - ((1 - θ) • y1 + θ • y2)) := by abel
    rw [hsplit]
    exact Zonotope.reduceGirard_outer _ ρ (Zonotope.plus_outer _ _
      (Set.add_mem_add hlc (Interval.zonotope_contains _ hrest)))
  · -- at the end of the step: the end's set, plus the errors and the input
    intro htj
    obtain ⟨δe, ε, hδe, hε, heq⟩ := hcp
    choose δeg εg hδeg hεg heqg using hgp
    set y2 := b + ∑ i, β i • bg i with hy2
    have hy2m := LinearSys.aux_end rc rg (·.stop) hb' hbg hβ
    -- what is left: errors and input, in the time-point box
    have hrest : X - y2 ∈ tp.toSet := by
      rw [Interval.mem_vec_iff]
      intro r
      have hcr : (toRealMat C *ᵥ (exp (t • A) *ᵥ toRealVec c)) r = b r + δe r + ε r := by
        rw [htj, heq]; simp
      have hgi : ∀ i, (toRealMat C *ᵥ (exp (t • A) *ᵥ fun r => toReal (G r i))) r =
          bg i r + δeg i r + εg i r := fun i => by
        rw [htj, heqg i]; simp
      -- the rest, row by row
      have hval : (X - y2) r = (ε r + ∑ i, β i * εg i r) + (δe r + ∑ i, β i * δeg i r) +
          (toRealMat C *ᵥ y) r := by
        have h2r : y2 r = b r + ∑ i, β i * bg i r := by simp [hy2, Finset.sum_apply]
        rw [show (X - y2) r = X r - y2 r from rfl, hxr r, hcr, h2r]
        simp_rw [hgi]
        have : ∑ i, β i * (bg i r + δeg i r + εg i r) =
            ∑ i, β i * bg i r + ∑ i, β i * δeg i r + ∑ i, β i * εg i r := by
          simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; ring
      rw [hval]
      -- the errors and the input within the box, rounded outward
      have hE := abs_le.mp (hκs ▸ LinearSys.aux_errSum rc rg (·.err) hε hεg hβ r)
      have hD := abs_le.mp (hρe ▸ LinearSys.aux_errSum rc rg (·.stopErr) hδe hδeg hβ r)
      have hR := add_le_addUp (κs r) (ρe r)
      have hUr := hU r
      subst htp
      constructor
      · have e2 := subDown_le_sub (addDown (Ilo r) (mulDown Δt (minimum (Jlo r) zero)))
          (addUp (κs r) (ρe r))
        exact le_trans e2 (by linarith)
      · have e2 := add_le_addUp (addUp (Ihi r) (mulUp Δt (maximum (Jhi r) zero)))
          (addUp (κs r) (ρe r))
        exact le_trans (by linarith) e2
    have hsplit : X = y2 + (X - y2) := by abel
    rw [hsplit]
    exact Zonotope.reduceGirard_outer _ ρ (Zonotope.plus_outer _ _
      (Set.add_mem_add hy2m (Interval.zonotope_contains _ hrest)))

/-- An entry of a list read through its array. -/
private theorem LinearSys.aux_getD {α : Type} (l : List α) (d : α) (j : ℕ) (hj : j < l.length) :
    l.toArray.getD j d = l[j] := by
  simp [Array.getD, hj]

/-- A list of a list of lists read through its arrays. -/
private theorem LinearSys.aux_getD_map {α : Type} (L : List (List α)) (i : ℕ) (hi : i < L.length) :
    (L.map List.toArray).toArray.getD i #[] = L[i].toArray := by
  simp [Array.getD, hi]

/-- The steps from `j` on, with the input's sums so far and the sets so far: every set holds its
step, and there are `N` of them. -/
private theorem LinearSys.aux_loop (sys : LinearSys 𝕋 n) (B : Mat 𝕋 n m) (C : Mat 𝕋 o n)
    (c : Vec 𝕋 n) (G : Mat 𝕋 n h) (cU : Vec 𝕋 m) (GU : Mat 𝕋 m u) (ρU : Vec 𝕋 m)
    (hρU : ∀ l, ∑ k, |toReal (GU l k)| ≤ toReal (ρU l)) {Δt : 𝕋} (hΔt : 0 < toReal Δt)
    (ρ N : ℕ) (tc : Array (LinearSys.KrylovTrackStep 𝕋 o))
    (tg tb : Array (Array (LinearSys.KrylovTrackStep 𝕋 o)))
    (hc : ∀ j < N, LinearSys.aux_Holds C (toRealMat sys.A) (toRealVec c) (toReal Δt) j
      (tc.getD j LinearSys.step_krylovZeroStep))
    (hg : ∀ (i : Fin h), ∀ j < N, LinearSys.aux_Holds C (toRealMat sys.A)
      (fun r => toReal (G r i)) (toReal Δt) j ((tg.getD i.val #[]).getD j
        LinearSys.step_krylovZeroStep))
    (hb : ∀ (l : Fin m), ∀ j < N, LinearSys.aux_Holds C (toRealMat sys.A)
      (fun r => toReal (B r l)) (toReal Δt) j ((tb.getD l.val #[]).getD j
        LinearSys.step_krylovZeroStep)) : -- --- CONCL ---
    ∀ (L j : ℕ) (Ilo Ihi : Vec 𝕋 o) (out : List (Zonotope (Vec 𝕋 o) × Zonotope (Vec 𝕋 o))),
      j + L = N →
      LinearSys.aux_loInv (toRealMat sys.A) C (LinearSys.aux_U B cU GU) (toReal Δt) j Ilo →
      LinearSys.aux_upInv (toRealMat sys.A) C (LinearSys.aux_U B cU GU) (toReal Δt) j Ihi →
      out.length = j →
      (∀ k (hk : k < out.reverse.length),
        LinearSys.aux_Claim sys B C c G cU GU (toReal Δt) k out.reverse[k]) →
      ∀ res, res = LinearSys.step_krylovSteps (h := h) cU ρU Δt ρ tc tg tb L j Ilo Ihi out →
      res.length = N ∧ ∀ k (hk : k < res.length),
        LinearSys.aux_Claim sys B C c G cU GU (toReal Δt) k res[k] := by -- --- PROOF ---
  intro L
  induction L with
  | zero =>
    intro j Ilo Ihi out hjN _ _ hlen hout res hres
    subst hres
    simp only [LinearSys.step_krylovSteps]
    exact ⟨by rw [List.length_reverse]; omega, hout⟩
  | succ L ih =>
  intro j Ilo Ihi out hjN hlo hhi hlen hout res hres
  subst hres
  -- step `j`'s sets, then the steps after it
  have hjlt : j < N := by omega
  have hs := LinearSys.aux_sets sys B C c G cU GU ρU hρU hΔt ρ j (hc j hjlt)
    (fun i => hg i j hjlt) (fun l => hb l j hjlt) hlo hhi
  simp only [LinearSys.step_krylovSteps]
  refine ih (j + 1) _ _ _ (by omega) hs.2.1 hs.2.2 (by simp [hlen]) (fun k hk => ?_) _ rfl
  -- the sets so far, and step `j`'s at the end
  simp only [List.reverse_cons, List.getElem_append, List.length_reverse]
  split_ifs with hkj
  · exact hout k (by rw [List.length_reverse]; exact hkj)
  · simp only [List.length_reverse, List.length_cons] at hk
    have hk' : k = j := by omega
    subst hk'
    simp only [hlen, Nat.sub_self, List.getElem_singleton]
    exact hs.1


-- =======================================  MAIN THEOREM  ======================================= --

/-- The sound Krylov reach holds every output of `ẋ = Ax + Bu`, `y = Cx` from `⟨c, G⟩` with
`u(t) ∈ ⟨c_U, G_U⟩`: over each step in its time-interval set, at its end in its time-point set. -/
theorem LinearSys.reachKrylovSoundFloat_outer (sys : LinearSys 𝕋 n) (p q : ℕ) (εb : 𝕋)
    {B : Mat 𝕋 n m} {C : Mat 𝕋 o n} {c : Vec 𝕋 n} {G : Mat 𝕋 n h} {cU : Vec 𝕋 m}
    {GU : Mat 𝕋 m u} {plans : List (List (ℕ × ℕ))} {cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)}
    {Δt : 𝕋} {N ρ : ℕ} : -- --- CONCL ---
    ∀ out ∈ LinearSys.reachKrylovSoundFloat p q εb sys.A B C c G cU GU plans cert Δt N ρ,
      out.length = N ∧ ∀ j (hj : j < out.length) (t : ℝ), (j : ℝ) * toReal Δt ≤ t →
        t ≤ ((j : ℝ) + 1) * toReal Δt → ∀ β : Fin h → ℝ, (∀ i, |β i| ≤ 1) →
        ∀ y ∈ sys.inputReach (S := ExactSet)
          ((fun γ => toRealMat B *ᵥ (toRealVec cU + toRealMat GU *ᵥ γ)) '' Set.Icc (-1) 1) t,
          toRealMat C *ᵥ (exp (t • toRealMat sys.A) *ᵥ (toRealVec c + toRealMat G *ᵥ β) + y)
            ∈ out[j].2.toSet ∧
          (t = ((j : ℝ) + 1) * toReal Δt → toRealMat C *ᵥ (exp (t • toRealMat sys.A) *ᵥ
            (toRealVec c + toRealMat G *ᵥ β) + y) ∈ out[j].1.toSet) := by -- --- PROOF ---
  intro out hout
  rw [Option.mem_def] at hout
  unfold LinearSys.reachKrylovSoundFloat at hout
  split_ifs at hout with h0
  -- `Δt > 0` and `q ≥ 1`
  have hΔt : 0 < toReal Δt := by
    have h : ltStrict FloatOps.zero Δt = true := by
      revert h0; cases ltStrict FloatOps.zero Δt <;> simp
    simpa [toReal_zero] using toReal_lt_of_ltStrict h
  have hq : 1 ≤ q := by
    revert h0; cases ltStrict FloatOps.zero Δt <;> simp; omega
  set rows := LinearSys.step_krylovTable fun r => normUp 30 (C r) with hrowsdef
  have hrows : ∀ r, ‖fun i => toReal (C r i)‖₂ ≤ toReal (rows r) := fun r => by
    rw [hrowsdef, LinearSys.aux_table]
    exact norm₂_le_normUp 30 fun i => le_rfl
  -- the tracks of the center, the generators and the columns of `B`
  dsimp only at hout
  split at hout
  rotate_left
  · exact absurd hout (by simp)
  rename_i tc tg tb htc htg htb
  simp only [Option.some.injEq] at hout
  subst hout
  -- every vector's records hold their steps
  obtain ⟨hlg, hg⟩ := LinParamSys.mapM_eq_some htg
  obtain ⟨hlb, hb⟩ := LinParamSys.mapM_eq_some htb
  have vc := LinearSys.aux_vector p q hq εb sys.A C rows hrows cert hΔt N c _ tc htc
  have vg : ∀ i : Fin h, (tg[i.val]'(by rw [hlg]; simp)).length = N ∧
      ∀ j (hj : j < (tg[i.val]'(by rw [hlg]; simp)).length), LinearSys.aux_Holds C
        (toRealMat sys.A) (toRealVec fun r => G r i) (toReal Δt) j
          (tg[i.val]'(by rw [hlg]; simp))[j] :=
    fun i => LinearSys.aux_vector p q hq εb sys.A C rows hrows cert hΔt N _ _ _
      (by simpa using hg i.val (by rw [hlg]; simp))
  have vb : ∀ l : Fin m, (tb[l.val]'(by rw [hlb]; simp)).length = N ∧
      ∀ j (hj : j < (tb[l.val]'(by rw [hlb]; simp)).length), LinearSys.aux_Holds C
        (toRealMat sys.A) (toRealVec fun r => B r l) (toReal Δt) j
          (tb[l.val]'(by rw [hlb]; simp))[j] :=
    fun l => LinearSys.aux_vector p q hq εb sys.A C rows hrows cert hΔt N _ _ _
      (by simpa using hb l.val (by rw [hlb]; simp))
  -- the input generators' radius, and the steps from the start
  have hρU : ∀ l, ∑ k, |toReal (GU l k)| ≤ toReal (LinearSys.step_krylovTable
      (fun l => sumUp fun k => absolute (GU l k)) l) := fun l => by
    rw [LinearSys.aux_table]
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => (toReal_absolute _).symm))
      (sum_le_sumUp _)
  -- the loop from step 0, with no sums and no sets yet
  have hloop := LinearSys.aux_loop sys B C c G cU GU _ hρU hΔt ρ N tc.toArray
    (tg.map List.toArray).toArray (tb.map List.toArray).toArray
    (fun j hj => by
      rw [LinearSys.aux_getD tc _ j (by rw [vc.1]; exact hj)]
      exact vc.2 j (by rw [vc.1]; exact hj))
    (fun i j hj => by
      rw [LinearSys.aux_getD_map tg i.val (by rw [hlg]; simp),
        LinearSys.aux_getD _ _ j (by rw [(vg i).1]; exact hj)]
      exact (vg i).2 j (by rw [(vg i).1]; exact hj))
    (fun l j hj => by
      rw [LinearSys.aux_getD_map tb l.val (by rw [hlb]; simp),
        LinearSys.aux_getD _ _ j (by rw [(vb l).1]; exact hj)]
      exact (vb l).2 j (by rw [(vb l).1]; exact hj))
    N 0 (fun _ => FloatOps.zero) (fun _ => FloatOps.zero) [] (by omega)
    ⟨fun _ _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _), fun r => by simp [toReal_zero]⟩
    ⟨fun _ _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _), fun r => by simp [toReal_zero]⟩
    rfl (fun k hk => absurd hk (by simp)) _ rfl
  exact ⟨hloop.1, fun j hj t h1 h2 β hβ y hy => hloop.2 j hj t h1 h2 β hβ y hy⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
