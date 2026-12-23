module

public import Batteries.Data.Vector.Lemmas
public import CORALean.ContDynamics.NonlinearSys.Operations.AffinePullbackFloat
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.MtimesIntervalMatOuter
public import CORALean.ContSet.Interval.Float.Theorems.MulBetweenCorners
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter

@[expose] public section

/-!
# `affinePullback` encloses the field in the new coordinates

The values and the slopes go through the two matrices; the field stays Lipschitz near a box since
the change of coordinates is. The expansion about `v✱` is the one about `z✱`, a stored point, which
is why the model accepts no other point box; a box that is one point but not `v✱` is refused.

## Inputs
* `fm` – float model with Hessians
* `sys` – system it encloses
* `sys'` – system in the new coordinates
* `L` – matrix applied to the field
* `T` – matrix of the change of coordinates
* `zs` – point of the old coordinates
* `vs` – point of the new coordinates mapped to it

## Hypotheses
* `h` – the model encloses the system
* `hsys` – the field of `sys'` is that of `sys` in the new coordinates

## Conclusion
* the model in the new coordinates encloses the system there
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A box with no other point than `vs` holds only its value. -/
private theorem aux_at {vs : Vec 𝕋 n} {V : Interval (Vec 𝕋 n)}
    (hV : NonlinearSys.step_pullAt vs V = true) {v : Vec ℝ n} (hv : v ∈ V.toSet) :
    v = toRealVec vs := by
  funext i
  obtain ⟨h1, h2⟩ := of_decide_eq_true hV i
  obtain ⟨h3, h4⟩ := Interval.mem_vec_iff.mp hv i
  exact le_antisymm (h4.trans (toReal_le_of_le h2)) ((toReal_le_of_le h1).trans h3)

/-- The box holds the images of the points of `V`. -/
private theorem aux_box {T : Mat 𝕋 n n} {zs vs : Vec 𝕋 n} {V : Interval (Vec 𝕋 n)}
    {v : Vec ℝ n} (hv : v ∈ V.toSet) : -- --- CONCL ---
    toRealVec zs + toRealMat T *ᵥ (v - toRealVec vs) ∈
      (NonlinearSys.step_pullBox T zs vs V).toSet := by -- --- PROOF ---
  unfold NonlinearSys.step_pullBox
  split_ifs with hV
  · rw [aux_at hV hv, sub_self, Matrix.mulVec_zero, add_zero]
    exact Interval.mem_point (α := Vec 𝕋 n) zs
  · simp only [Interval.materialise_eq]
    refine Interval.plus_outer _ _ (Set.add_mem_add (Interval.mem_point (α := Vec 𝕋 n) zs)
      (Interval.mtimesIntervalMat_outer _ _ (Set.mem_iUnion₂.mpr
        ⟨toRealMat T, Interval.mem_point (α := Mat 𝕋 n n) T, _, ?_, rfl⟩)))
    rw [sub_eq_add_neg, ← toRealVec_neg]
    exact Interval.plus_outer _ _ (Set.add_mem_add hv (Interval.mem_point (α := Vec 𝕋 n) (-vs)))

/-- `T̂ (v, u) = (T v, u)`. -/
private theorem aux_hat (T : Mat 𝕋 n n) (v : Vec ℝ n) (u : Vec ℝ m) : -- --- CONCL ---
    toRealMat (NonlinearSys.step_pullHat (m := m) T) *ᵥ Fin.append v u =
      Fin.append (toRealMat T *ᵥ v) u := by -- --- PROOF ---
  funext a
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a
  · simp [Matrix.mulVec, dotProduct, toRealMat, NonlinearSys.step_pullHat, Fin.sum_univ_add,
      toReal_zero]
  · simp only [Matrix.mulVec, dotProduct, toRealMat, NonlinearSys.step_pullHat, Fin.sum_univ_add,
      Fin.addCases_right, Fin.addCases_left, Fin.append_left, Fin.append_right, toReal_zero,
      zero_mul, Finset.sum_const_zero, zero_add]
    simp [apply_ite toReal, toReal_one, toReal_zero]

/-- The sum of the Hessians holds the sum of the matrices in them. -/
private theorem aux_sum {k : ℕ} (l : Vec 𝕋 n) {H : Fin n → Interval (Mat 𝕋 k k)}
    {M : Fin n → Mat ℝ k k} (hM : ∀ j, M j ∈ (H j).toSet) : -- --- CONCL ---
    (Matrix.of fun a b => ∑ j, toReal (l j) * M j a b : Mat ℝ k k) ∈
      (NonlinearSys.step_pullSum l H).toSet := by -- --- PROOF ---
  refine Interval.mem_mat_iff.mpr fun a b => ?_
  have hj := fun j => Interval.mem_mat_iff.mp (hM j) a b
  have hm := fun j => Interval.mul_between_corners (le_refl (toReal (l j))) le_rfl (hj j).1 (hj j).2
  exact ⟨(sumDown_le_sum _).trans (Finset.sum_le_sum fun j _ => (hm j).1),
    (Finset.sum_le_sum fun j _ => (hm j).2).trans (sum_le_sumUp _)⟩

/-- The quadratic form of `T̂ᵀ (∑ₖ lₖ Mₖ) T̂` is `∑ₖ lₖ` times those of `Mₖ` after `T̂`. -/
private theorem aux_quad {k : ℕ} (l : Vec ℝ n) (M : Fin n → Mat ℝ k k) (T : Mat ℝ k k)
    (e : Vec ℝ k) : -- --- CONCL ---
    e ⬝ᵥ ((Tᵀ * (Matrix.of fun a b => ∑ j, l j * M j a b : Mat ℝ k k) * T) *ᵥ e) =
      ∑ j, l j * ((T *ᵥ e) ⬝ᵥ (M j *ᵥ (T *ᵥ e))) := by -- --- PROOF ---
  have hS : (Matrix.of fun a b => ∑ j, l j * M j a b : Mat ℝ k k) = ∑ j, l j • M j := by
    ext a b
    simp [Matrix.sum_apply]
  rw [hS, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The Hessian box holds `T̂ᵀ (∑ₖ L i k Hₖ) T̂` for matrices `Hₖ` of the model's Hessian boxes. -/
private theorem aux_hess {fm : NonlinearSys.FloatHessModel 𝕋 n m} {L T : Mat 𝕋 n n}
    {zs vs : Vec 𝕋 n} {V : Interval (Vec 𝕋 n)} {U : Interval (Vec 𝕋 m)}
    {H : Fin n → Mat ℝ (n + m) (n + m)}
    (hH : ∀ k, H k ∈ (fm.hess (NonlinearSys.step_pullBox T zs vs V) U k).toSet)
    (i : Fin n) : -- --- CONCL ---
    (toRealMat (NonlinearSys.step_pullHat (m := m) T))ᵀ *
      (Matrix.of fun a b => ∑ j, toReal (L i j) * H j a b : Mat ℝ (n + m) (n + m)) *
        toRealMat (NonlinearSys.step_pullHat (m := m) T) ∈
      ((fm.affinePullback L T zs vs).hess V U i).toSet := by -- --- PROOF ---
  simp only [NonlinearSys.FloatHessModel.affinePullback, Interval.materialiseMat_eq]
  rw [Vector.get_ofFn]
  refine Interval.matMul_outer _ _ (Interval.matMul_outer _ _
    (Interval.mem_mat_iff.mpr fun a b => ⟨le_rfl, le_rfl⟩) (aux_sum (L i) fun j => ?_))
      (Interval.mem_mat_iff.mpr fun a b => ⟨le_rfl, le_rfl⟩)
  rw [Vector.get_ofFn]
  exact hH j


-- =======================================  MAIN THEOREM  ======================================= --

/-- The model in the new coordinates encloses the field `L f(zs + T (v - vs), u)`. -/
theorem NonlinearSys.FloatHessModel.Encloses.affinePullback
    {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys sys' : NonlinearSys n m} (h : fm.Encloses sys)
    (L T : Mat 𝕋 n n) (zs vs : Vec 𝕋 n) (hsys : ∀ v u, sys'.f v u =
      toRealMat L *ᵥ sys.f (toRealVec zs + toRealMat T *ᵥ (v - toRealVec vs)) u) : -- --- CONCL ---
    (fm.affinePullback L T zs vs).Encloses sys' := by -- --- PROOF ---
  have hL : toRealMat L ∈ (Interval.point L).toSet := Interval.mem_point (α := Mat 𝕋 n n) L
  have hT : toRealMat T ∈ (Interval.point T).toSet := Interval.mem_point (α := Mat 𝕋 n n) T
  have hdif : ∀ v v' : Vec ℝ n, toRealVec zs + toRealMat T *ᵥ (v - toRealVec vs) -
      (toRealVec zs + toRealMat T *ᵥ (v' - toRealVec vs)) = toRealMat T *ᵥ (v - v') := by
    intro v v'
    rw [add_sub_add_left_eq_sub, ← Matrix.mulVec_sub, sub_sub_sub_cancel_right]
  have hdom : ∀ {V : Interval (Vec 𝕋 n)} {U : Interval (Vec 𝕋 m)},
      (fm.affinePullback L T zs vs).dom V U = true →
        fm.dom (NonlinearSys.step_pullBox T zs vs V) U = true := fun hD =>
    ((Bool.and_eq_true _ _).mp hD).2
  refine ⟨⟨fun V U hD v hv u hu => ?_, fun V U hD v hv v' hv' u hu u' hu' => ?_,
    fun V U hD => ?_⟩, fun V U ws us hD hDs hws hus v hv u hu => ?_⟩
  -- 1. the field
  · rw [hsys]
    simp only [NonlinearSys.FloatHessModel.affinePullback, Interval.materialise_eq]
    exact Interval.mtimesIntervalMat_outer _ _ (Set.mem_iUnion₂.mpr ⟨_, hL, _,
      h.f_mem _ U (hdom hD) _ (aux_box hv) u hu, rfl⟩)
  -- 2. the slope
  · obtain ⟨Jx, hJx, Ju, hJu, he⟩ := h.slope_mem _ U (hdom hD) _ (aux_box hv) _ (aux_box hv')
      u hu u' hu'
    refine ⟨toRealMat L * Jx * toRealMat T, ?_, toRealMat L * Ju, ?_, ?_⟩
    · simp only [NonlinearSys.FloatHessModel.affinePullback, Interval.materialiseMat_eq]
      exact Interval.matMul_outer _ _ (Interval.matMul_outer _ _ hL hJx) hT
    · simp only [NonlinearSys.FloatHessModel.affinePullback, Interval.materialiseMat_eq]
      exact Interval.matMul_outer _ _ hL hJu
    · rw [hsys, hsys, ← Matrix.mulVec_sub, he, hdif, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  -- 3. Lipschitz near the box, as the change of coordinates is
  · obtain ⟨r, hr, K, hK, hlip⟩ := h.lipschitz_near _ U (hdom hD)
    set φ : Vec ℝ n → Vec ℝ n := fun v => toRealVec zs + toRealMat T *ᵥ (v - toRealVec vs)
    -- both matrices are bounded, so points near `V` go to points near its image
    obtain ⟨a, ha, hTn⟩ : ∃ a > 0, ∀ v, ‖toRealMat T *ᵥ v‖ ≤ a * ‖v‖ := by
      obtain ⟨a, ha, h⟩ := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin
        (toRealMat T))).bound
      exact ⟨a, ha, h⟩
    obtain ⟨b, hb, hLn⟩ : ∃ b > 0, ∀ v, ‖toRealMat L *ᵥ v‖ ≤ b * ‖v‖ := by
      obtain ⟨b, hb, h⟩ := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin
        (toRealMat L))).bound
      exact ⟨b, hb, h⟩
    have hmem : ∀ v ∈ Metric.thickening (r / a) V.toSet,
        φ v ∈ Metric.thickening r (NonlinearSys.step_pullBox T zs vs V).toSet := by
      intro v hv
      obtain ⟨w, hw, hvw⟩ := Metric.mem_thickening_iff.mp hv
      refine Metric.mem_thickening_iff.mpr ⟨φ w, aux_box hw, ?_⟩
      rw [dist_eq_norm, hdif]
      rw [dist_eq_norm, lt_div_iff₀ ha] at hvw
      exact (hTn _).trans_lt (by linarith)
    -- the constant is the product of the three
    refine ⟨r / a, div_pos hr ha, b * (K * a), by positivity, fun v hv v' hv' u hu => ?_⟩
    rw [hsys, hsys, ← Matrix.mulVec_sub]
    calc _ ≤ b * (K * ‖φ v - φ v'‖) := (hLn _).trans
          (mul_le_mul_of_nonneg_left (hlip _ (hmem v hv) _ (hmem v' hv') u hu) hb.le)
      _ ≤ b * (K * (a * ‖v - v'‖)) := by
          rw [hdif]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hTn _) hK) hb.le
      _ = _ := by ring
  -- 4. the expansion: the point box is `v✱`, its image the stored point `z✱`
  · have hat : NonlinearSys.step_pullAt vs (Interval.point ws) = true := by
      rcases (Bool.or_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hDs).1 with h1 | h1
      · exact h1
      · obtain ⟨i, hi⟩ := of_decide_eq_true h1
        exact absurd (toReal_lt_of_ltStrict hi) (lt_irrefl _)
    have hwv := aux_at hat (Interval.mem_point (α := Vec 𝕋 n) ws)
    have hbox : NonlinearSys.step_pullBox T zs vs (Interval.point ws) = Interval.point zs := by
      rw [NonlinearSys.step_pullBox, if_pos hat]
    replace hwv : toRealVec ws = toRealVec vs := hwv
    have hz : toRealVec zs ∈ (NonlinearSys.step_pullBox T zs vs V).toSet := by
      have := aux_box (T := T) (zs := zs) (vs := vs) hws
      rwa [hwv, sub_self, Matrix.mulVec_zero, add_zero] at this
    -- the expansion of the old field about it
    have hDs' := hdom hDs
    rw [hbox] at hDs'
    obtain ⟨Jx, hJx, Ju, hJu, H, hH, he⟩ := h.taylor_mem _ U zs us (hdom hD) hDs' hz hus _
      (aux_box hv) u hu
    refine ⟨toRealMat L * Jx * toRealMat T, ?_, toRealMat L * Ju, ?_, fun i =>
      (toRealMat (NonlinearSys.step_pullHat (m := m) T))ᵀ *
        (Matrix.of fun a b => ∑ j, toReal (L i j) * H j a b : Mat ℝ (n + m) (n + m)) *
          toRealMat (NonlinearSys.step_pullHat (m := m) T), fun i => ?_, ?_⟩
    · simp only [NonlinearSys.FloatHessModel.affinePullback, Interval.materialiseMat_eq, hbox]
      exact Interval.matMul_outer _ _ (Interval.matMul_outer _ _ hL hJx) hT
    · simp only [NonlinearSys.FloatHessModel.affinePullback, Interval.materialiseMat_eq, hbox]
      exact Interval.matMul_outer _ _ hL hJu
    · exact aux_hess hH i
    -- and its value in the new coordinates
    · have hdz : toRealVec zs + toRealMat T *ᵥ (v - toRealVec vs) - toRealVec zs =
          toRealMat T *ᵥ (v - toRealVec vs) := add_sub_cancel_left _ _
      rw [hsys, hsys, hwv, sub_self, Matrix.mulVec_zero, add_zero, ← Matrix.mulVec_sub, he, hdz,
        Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
      congr 1
      funext i
      rw [aux_quad (fun j => toReal (L i j)) H, aux_hat, Finset.sum_div]
      show ∑ j, toReal (L i j) * _ = _
      exact Finset.sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
