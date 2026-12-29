module

public import CORALean.ContDynamics.LinearSys.Theorems.SampledDistanceFloatSound
public import CORALean.ContDynamics.NonlinearSys.Operations.InnerCutFloat
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# The polytope of an inner step lies in the image of the start polytope, whatever the error

The Minkowski difference of [1, Alg. 1] with rounded matrices. For the polytope `N y ≤ offset` that
`innerCutFloat` returns: `M` is invertible, since `K M` is
within `1/2` of the identity; `y + e` is `M (x - xs) + c` for a state `x` of the start polytope, for
every `y` of the polytope and every `e` of the box of the error; and that box holds the difference
between a run of the step and this map. With `w = M⁻¹(y + e - c)`, `C w = N(y + e - c) + (C K -
N)(y + e - c) + C(1 - K M) w`, and `|w| ≤ |K (y + e - c)| + |w| / 2` bounds the last term.

## Inputs
* `A` – matrix of the linearization
* `M` – computed exponential
* `K` – computed inverse of the exponential
* `Δt` – step size
* `C` – normals of the start polytope
* `d` – offsets of the start polytope
* `X` – box of the start polytope
* `xs` – expansion point
* `Z` – box of the error
* `Y` – box of the polytope before the last correction

## Hypotheses
* none

## Conclusion
* where `Y` holds the polytope before the last correction, the matrix is invertible, the preimages
  lie in the start polytope, the errors in the box

## References

* [1] [M. Wetzlinger, A. Kulmburg and M. Althoff. "Inner Approximations of Reachable Sets for
      Nonlinear Systems using the Minkowski Difference". IEEE Control Systems Letters,
      2024.](../../../../../references/2024/wetzlinger-lcss-inner-minkowski-difference.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The bound of the distance of a point between two floats to a third one. -/
private theorem aux_reach {lo hi c : 𝕋} {x : ℝ} (h₁ : toReal lo ≤ x)
    (h₂ : x ≤ toReal hi) : -- --- CONCL ---
    |x - toReal c| ≤ toReal (NonlinearSys.step_cutReach lo hi c) := by -- --- PROOF ---
  rw [NonlinearSys.step_cutReach, toReal_maximum, toReal_absolute, toReal_absolute, abs_le]
  have h3 := sub_le_subUp hi c
  have h4 := sub_le_subUp c lo
  have h5 := le_abs_self (toReal (subUp hi c))
  have h6 := le_abs_self (toReal (subUp c lo))
  exact ⟨by linarith [le_max_right |toReal (subUp hi c)| |toReal (subUp c lo)|],
    by linarith [le_max_left |toReal (subUp hi c)| |toReal (subUp c lo)|]⟩

/-- The bound of a distance is not negative. -/
private theorem aux_reach_nonneg (lo hi c : 𝕋) :
    0 ≤ toReal (NonlinearSys.step_cutReach lo hi c) := by
  rw [NonlinearSys.step_cutReach, toReal_maximum, toReal_absolute]
  exact (abs_nonneg _).trans (le_max_left _ _)

/-- The offset before the last correction, rounded down. -/
private theorem aux_offset (a b c r : 𝕋) :
    toReal (subDown (addDown (subDown a b) c) r)
      ≤ toReal a - toReal b + toReal c - toReal r := by
  have h1 := subDown_le_sub (addDown (subDown a b) c) r
  have h2 := addDown_le_add (subDown a b) c
  have h3 := subDown_le_sub a b
  linarith

/-- An entry of a product is at most the row sum of the magnitudes times bounds. -/
private theorem aux_abs_row {l : ℕ} (B : Mat ℝ l n) {x b : Vec ℝ n} (hb : ∀ j, |x j| ≤ b j)
    (i : Fin l) : |(B *ᵥ x) i| ≤ ∑ j, |B i j| * b j := by
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)

/-- The algebra of the correction over the reals. -/
private theorem aux_preimage {M K : Mat ℝ n n} {C N : Mat ℝ k n} {κ ω : ℝ} {z : Vec ℝ n}
    {q : Vec ℝ n} (hκ0 : 0 ≤ κ) (hκ : ∀ i, ∑ j, |(1 - K * M) i j| ≤ κ) (hκ2 : κ ≤ 1 / 2)
    (hω0 : 0 ≤ ω) (hq : ∀ j, |z j| ≤ q j) (hω : ∀ i, 2 * ∑ j, |K i j| * q j ≤ ω) : -- --- CONCL ---
    IsUnit M.det ∧ ∀ w, M *ᵥ w = z → ∀ i,
      (C *ᵥ w) i ≤ (N *ᵥ z) i + ∑ j, |(C * K - N) i j| * q j
        + (∑ j, |C i j|) * κ * ω := by -- --- PROOF ---
  -- 1. `K M` is a unit, so `M` is one
  have hunit : IsUnit M.det := by
    have hn : ‖1 - K * M‖ < 1 := by
      refine lt_of_le_of_lt ?_ (by norm_num : (1 / 2 : ℝ) < 1)
      rw [Matrix.linfty_opNorm_def]
      refine NNReal.coe_le_coe.mpr (Finset.sup_le (a := ⟨1 / 2, by norm_num⟩) fun i _ => ?_)
      rw [← NNReal.coe_le_coe]
      push_cast
      exact (hκ i).trans hκ2
    have h := isUnit_one_sub_of_norm_lt_one hn
    rw [sub_sub_cancel] at h
    have h2 := (Matrix.isUnit_iff_isUnit_det _).mp h
    rw [Matrix.det_mul] at h2
    exact isUnit_of_mul_isUnit_right h2
  refine ⟨hunit, fun w hw i => ?_⟩
  -- 2. `w = K z + (1 - K M) w`, so that `|w| ≤ ω`
  have hsplit : w = K *ᵥ z + (1 - K * M) *ᵥ w := by
    rw [← hw, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    abel
  have hR : ∀ i, |((1 - K * M) *ᵥ w) i| ≤ κ * ‖w‖ := fun i => by
    refine (aux_abs_row _ (b := fun _ => ‖w‖) (fun j => norm_le_pi_norm w j) i).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hκ i) (norm_nonneg _)
  have hwω : ‖w‖ ≤ ω := by
    have h1 : ‖w‖ ≤ ω / 2 + ‖w‖ / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      calc |w i| = |(K *ᵥ z) i + ((1 - K * M) *ᵥ w) i| := by rw [← Pi.add_apply, ← hsplit]
        _ ≤ |(K *ᵥ z) i| + |((1 - K * M) *ᵥ w) i| := abs_add_le _ _
        _ ≤ ω / 2 + ‖w‖ / 2 := by
          have h2 := aux_abs_row K hq i
          have h3 := hω i
          have h4 := (hR i).trans (mul_le_mul_of_nonneg_right hκ2 (norm_nonneg w))
          linarith
    linarith
  -- 3. the row `i`
  have hrow : (C *ᵥ w) i = (N *ᵥ z) i + ((C * K - N) *ᵥ z) i
      + (C *ᵥ ((1 - K * M) *ᵥ w)) i := by
    conv_lhs => rw [hsplit]
    simp only [Matrix.mulVec_add, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply,
      Pi.sub_apply]
    ring
  rw [hrow]
  have h1 : ((C * K - N) *ᵥ z) i ≤ ∑ j, |(C * K - N) i j| * q j :=
    (le_abs_self _).trans (aux_abs_row _ hq i)
  have h2 : (C *ᵥ ((1 - K * M) *ᵥ w)) i ≤ (∑ j, |C i j|) * κ * ω := by
    refine (le_abs_self _).trans ((aux_abs_row C (b := fun _ => κ * ω) (fun j =>
      (hR j).trans (mul_le_mul_of_nonneg_left hwω hκ0)) i).trans (le_of_eq ?_))
    rw [mul_assoc, Finset.sum_mul]
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.innerCutFloat_mem {A M K : Mat 𝕋 n n} {Δt : 𝕋} {C : Mat 𝕋 k n} {d : Vec 𝕋 k}
    {X : Interval (Vec 𝕋 n)} {xs : Vec 𝕋 n} {Z Y : Interval (Vec 𝕋 n)} : -- --- CONCL ---
    ∀ R ∈ NonlinearSys.innerCutFloat A M K Δt C d X xs Z Y,
      (∀ y, (∀ i, (toRealMat R.normal *ᵥ y) i ≤ toReal (R.offset₀ i)) → y ∈ Y.toSet) →
      IsUnit (toRealMat M).det ∧ (∀ j, 0 ≤ toReal (R.radius j)) ∧
      (∀ y, (∀ i, (toRealMat R.normal *ᵥ y) i ≤ toReal (R.offset i)) →
        ∀ e : Vec ℝ n, (∀ j, |e j| ≤ toReal (R.radius j)) →
          ∃ x, (∀ i, (toRealMat C *ᵥ x) i ≤ toReal (d i)) ∧
            toRealMat M *ᵥ (x - toRealVec xs) + toRealVec R.center = y + e) ∧
      ∀ x ∈ X.toSet, ∀ z ∈ Z.toSet, ∀ j,
        |(z + exp (toReal Δt • toRealMat A) *ᵥ (x - toRealVec xs)
          - (toRealMat M *ᵥ (x - toRealVec xs) + toRealVec R.center)) j|
            ≤ toReal (R.radius j) := by -- --- PROOF ---
  intro R hR hY
  simp only [NonlinearSys.innerCutFloat, Option.mem_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Interval.materialise_eq,
    Interval.materialiseMat_eq, Option.guard_eq_some'] at hR
  obtain ⟨δ, hδ, -, hκ2, rfl⟩ := hR
  -- 1. the names of the stored parts
  have hpt : ∀ v : Vec 𝕋 n, (Interval.point v).inf = v := fun _ => rfl
  have hpk : ∀ v : Vec 𝕋 k, (Interval.point v).inf = v := fun _ => rfl
  simp only [hpt, hpk] at hY ⊢
  set c := Z.center with hc
  set s := sumUp fun j => NonlinearSys.step_cutReach (X.inf j) (X.sup j) (xs j) with hs
  set r : Vec 𝕋 n := fun j =>
    addUp (NonlinearSys.step_cutReach (Z.inf j) (Z.sup j) (c j)) (mulUp δ s) with hr
  set CK := Interval.matMul (Interval.point C) (Interval.point K) with hCK
  set N := CK.inf with hN
  set KM := Interval.matMul (Interval.point K) (Interval.point M) with hKM
  set κ := maximum FloatOps.zero (maximumOver fun i => sumUp fun j =>
    NonlinearSys.step_cutReach (KM.inf i j) (KM.sup i j) (if i = j then one else FloatOps.zero))
    with hκ
  set q : Vec 𝕋 n := fun j =>
    addUp (NonlinearSys.step_cutReach (Y.inf j) (Y.sup j) (c j)) (r j) with hq
  set w₀ := maximum FloatOps.zero (maximumOver fun i => sumUp fun j =>
    mulUp (absolute (K i j)) (q j)) with hw₀
  -- 2. the distance of the exponential and the reach of the start box
  have hδM := (LinearSys.sampledDistanceFloat_sound (q := 0) A _ Δt M hδ).1
  have hs0 : 0 ≤ toReal s :=
    (Finset.sum_nonneg fun j _ => aux_reach_nonneg _ _ _).trans (sum_le_sumUp _)
  have hδs : ∀ x ∈ X.toSet, ∀ j,
      |((exp (toReal Δt • toRealMat A) - toRealMat M) *ᵥ (x - toRealVec xs)) j|
        ≤ toReal (mulUp δ s) := by
    intro x hx j
    have hδ0 : 0 ≤ toReal δ := (abs_nonneg _).trans (hδM j j)
    refine le_trans ?_ (mul_le_mulUp δ s)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sumUp _) hδ0)
    rw [Finset.mul_sum]
    -- the sum over the row, entry by entry
    refine (aux_abs_row _ (b := fun l => toReal (NonlinearSys.step_cutReach (X.inf l) (X.sup l)
      (xs l))) (fun l => aux_reach (hx l).1 (hx l).2) j).trans (Finset.sum_le_sum fun l _ => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (aux_reach_nonneg _ _ _)
    rw [Matrix.sub_apply, abs_sub_comm]
    exact hδM j l
  -- the radius is not negative
  have hr0 : ∀ j, 0 ≤ toReal (r j) := by
    intro j
    have h1 := add_le_addUp (NonlinearSys.step_cutReach (Z.inf j) (Z.sup j) (c j)) (mulUp δ s)
    have h2 := aux_reach_nonneg (Z.inf j) (Z.sup j) (c j)
    have h3 := mul_le_mulUp δ s
    have h4 := mul_nonneg ((abs_nonneg _).trans (hδM j j)) hs0
    show 0 ≤ toReal (addUp _ _)
    linarith
  -- 3. the matrices of the correction
  have hCKm : toRealMat C * toRealMat K ∈ CK.toSet :=
    Interval.matMul_outer _ _ (Interval.mem_point C) (Interval.mem_point K)
  have hKMm : toRealMat K * toRealMat M ∈ KM.toSet :=
    Interval.matMul_outer _ _ (Interval.mem_point K) (Interval.mem_point M)
  have hκ0 : 0 ≤ toReal κ := by rw [hκ, toReal_maximum, toReal_zero]; exact le_max_left _ _
  have hw0 : 0 ≤ toReal w₀ := by rw [hw₀, toReal_maximum, toReal_zero]; exact le_max_left _ _
  -- the rows of `1 - K M`
  have hκs : ∀ i, ∑ j, |(1 - toRealMat K * toRealMat M) i j| ≤ toReal κ := by
    intro i
    refine le_trans ?_ ((le_maximumOver _ i).trans (by
      rw [hκ, toReal_maximum]; exact le_max_right _ _))
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_le_sumUp _)
    have h := aux_reach (c := if i = j then FloatOps.one else FloatOps.zero)
      (Interval.mem_mat_iff.mp hKMm i j).1 (Interval.mem_mat_iff.mp hKMm i j).2
    rw [Matrix.sub_apply, abs_sub_comm, Matrix.one_apply]
    rw [apply_ite toReal, toReal_one, toReal_zero] at h
    exact h
  have hκh : toReal κ ≤ 1 / 2 := by
    have h := toReal_le_of_le hκ2
    rwa [toReal_half, toReal_one] at h
  -- the reach of the preimages
  have hω : ∀ i, 2 * ∑ j, |toRealMat K i j| * toReal (q j) ≤ toReal (addUp w₀ w₀) := by
    intro i
    have h1 : ∑ j, |toRealMat K i j| * toReal (q j) ≤ toReal w₀ := by
      refine le_trans ?_ ((le_maximumOver _ i).trans (by
        rw [hw₀, toReal_maximum]; exact le_max_right _ _))
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_le_sumUp _)
      have h := mul_le_mulUp (absolute (K i j)) (q j)
      rwa [toReal_absolute] at h
    have h2 := add_le_addUp w₀ w₀
    linarith
  have hω0 : 0 ≤ toReal (addUp w₀ w₀) := by
    have h2 := add_le_addUp w₀ w₀
    linarith
  -- the rounding of the normals
  have hD : ∀ i j, |(toRealMat C * toRealMat K - toRealMat N) i j|
      ≤ toReal (NonlinearSys.step_cutReach (CK.inf i j) (CK.sup i j) (N i j)) := fun i j =>
    aux_reach (Interval.mem_mat_iff.mp hCKm i j).1 (Interval.mem_mat_iff.mp hCKm i j).2
  have hq0 : ∀ j, 0 ≤ toReal (q j) := by
    intro j
    have h1 := add_le_addUp (NonlinearSys.step_cutReach (Y.inf j) (Y.sup j) (c j)) (r j)
    have h2 := aux_reach_nonneg (Y.inf j) (Y.sup j) (c j)
    have h3 := hr0 j
    show 0 ≤ toReal (addUp _ _)
    linarith
  -- 4. the correction of the row `i`, not negative
  set corr : Vec 𝕋 k := fun i => addUp (sumUp fun j =>
      mulUp (NonlinearSys.step_cutReach (CK.inf i j) (CK.sup i j) (N i j)) (q j))
    (mulUp (mulUp (sumUp fun j => absolute (C i j)) κ) (addUp w₀ w₀)) with hcorr
  have hcorrle : ∀ i, ∑ j, |(toRealMat C * toRealMat K - toRealMat N) i j| * toReal (q j)
      + (∑ j, |toRealMat C i j|) * toReal κ * toReal (addUp w₀ w₀) ≤ toReal (corr i) := by
    intro i
    refine le_trans (add_le_add ?_ ?_) (add_le_addUp _ _)
    · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_le_sumUp _)
      exact (mul_le_mul_of_nonneg_right (hD i j) (hq0 j)).trans (mul_le_mulUp _ _)
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ hω0) (mul_le_mulUp _ _)
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hκ0) (mul_le_mulUp _ _)
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_le_sumUp _)
      exact (toReal_absolute (C i j)).ge
  have hcorr0 : ∀ i, 0 ≤ toReal (corr i) := fun i => le_trans (add_nonneg
    (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hq0 j))
    (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _) hκ0) hω0)) (hcorrle i)
  refine ⟨?_, hr0, ?_, ?_⟩
  · exact (aux_preimage (C := toRealMat C) (N := toRealMat N) (z := 0) hκ0 hκs hκh hω0
      (fun j => by simpa using hq0 j) hω).1
  · -- 5. a preimage of `y + e` is a state of the start polytope
    intro y hy e he
    have hyY : y ∈ Y.toSet := hY y fun i =>
      (hy i).trans ((subDown_le_sub _ (corr i)).trans (sub_le_self _ (hcorr0 i)))
    -- the point with the error is within `q` of the center
    set z : Vec ℝ n := y + e - toRealVec c with hz
    have hzq : ∀ j, |z j| ≤ toReal (q j) := by
      intro j
      have h1 := aux_reach (c := c j) (hyY j).1 (hyY j).2
      have h2 := add_le_addUp (NonlinearSys.step_cutReach (Y.inf j) (Y.sup j) (c j)) (r j)
      refine le_trans ?_ h2
      have h3 : z j = (y j - toReal (c j)) + e j := by
        simp only [hz, Pi.sub_apply, Pi.add_apply, toRealVec]; ring
      rw [h3]
      exact (abs_add_le _ _).trans (add_le_add h1 (he j))
    obtain ⟨hunit, hpre⟩ := aux_preimage (C := toRealMat C) (N := toRealMat N) hκ0 hκs hκh hω0
      hzq hω
    set w := (toRealMat M)⁻¹ *ᵥ z with hw
    have hMw : toRealMat M *ᵥ w = z := by
      rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    refine ⟨w + toRealVec xs, fun i => ?_, by rw [add_sub_cancel_right, hMw, hz]; abel⟩
    -- the row `i`: the correction and the error are paid by the offset
    have h1 := hpre w hMw i
    have h2 := (hy i).trans (subDown_le_sub _ (corr i))
    have h3 : (toRealMat N *ᵥ z) i = (toRealMat N *ᵥ y) i + (toRealMat N *ᵥ e) i
        - ∑ j, toReal (N i j) * toReal (c j) := by
      rw [hz, Matrix.mulVec_sub, Matrix.mulVec_add]; rfl
    -- the error costs `|N| r` at most
    have h4 : (toRealMat N *ᵥ e) i ≤ toReal (sumUp fun j => mulUp (absolute (N i j)) (r j)) := by
      rw [Matrix.mulVec, dotProduct]
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_le_sumUp _)
      refine le_trans ?_ (mul_le_mulUp _ _)
      rw [toReal_absolute]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (he j) (abs_nonneg _)
    have h5 : (toRealMat C *ᵥ toRealVec xs) i ≤ toReal (sumUp fun j => mulUp (C i j) (xs j)) := by
      rw [Matrix.mulVec, dotProduct]
      exact le_trans (Finset.sum_le_sum fun j _ => mul_le_mulUp _ _) (sum_le_sumUp _)
    have h6 : toReal (sumDown fun j => mulDown (N i j) (c j))
        ≤ ∑ j, toReal (N i j) * toReal (c j) :=
      (sumDown_le_sum _).trans (Finset.sum_le_sum fun j _ => mulDown_le_mul _ _)
    -- the offsets before the correction, and the correction
    have h7 := aux_offset (d i) (sumUp fun j => mulUp (C i j) (xs j))
      (sumDown fun j => mulDown (N i j) (c j)) (sumUp fun j => mulUp (absolute (N i j)) (r j))
    have h8 := hcorrle i
    rw [Matrix.mulVec_add, Pi.add_apply]
    linarith
  · -- 6. the error of a run
    intro x hx z hz j
    have h1 := hδs x hx j
    have h2 := aux_reach (c := c j) (hz j).1 (hz j).2
    have h3 := add_le_addUp (NonlinearSys.step_cutReach (Z.inf j) (Z.sup j) (c j)) (mulUp δ s)
    refine le_trans ?_ h3
    have h4 : (z + exp (toReal Δt • toRealMat A) *ᵥ (x - toRealVec xs)
        - (toRealMat M *ᵥ (x - toRealVec xs) + toRealVec c)) j = (z j - toReal (c j))
          + ((exp (toReal Δt • toRealMat A) - toRealMat M) *ᵥ (x - toRealVec xs)) j := by
      rw [Matrix.sub_mulVec]
      simp only [Pi.sub_apply, Pi.add_apply, toRealVec]
      ring
    rw [h4]
    exact (abs_add_le _ _).trans (add_le_add h2 h1)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
