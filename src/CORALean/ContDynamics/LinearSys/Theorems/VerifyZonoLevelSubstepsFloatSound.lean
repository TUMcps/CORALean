module

public import CORALean.ContDynamics.LinearSys.Definitions.IsVerifyZonoLevel
public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoLevelSubstepsFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.AbsEntryLeNorm
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.AbsSubSupLeWidth
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.NormScaleConjLeScaledNormUpFloat
public import CORALean.ContDynamics.LinearSys.Theorems.MemInputReachIffSum
public import CORALean.ContDynamics.LinearSys.Theorems.SubstepNodesFloatSound
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyInputSolutionFloat
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoLevelFloat
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter

@[expose] public section

/-!
# The enclosures from substeps hold what a step needs

`LinearSys.verifyZonoLevelSubstepsFloat` returns enclosures with `LinearSys.IsVerifyZonoLevel`, as
`LinearSys.verifyZonoLevelFloat` does. With `d(t) = e^{At} - 1 - (t/Δt)(e^{AΔt} - 1)` and
`t = jh + σ`, `d(t)` is `(1 - σ/h) d(jh) + (σ/h) d((j+1)h)` plus `e^{Ajh}` times the substep's
curvature at `σ`, `d(Δt) = 0`; the same for the integral. The varying input is the sum of its
substeps' (`LinearSys.mem_inputReach_iff_sum`), split into the mean and the rest.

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
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n p : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of a matrix of the box is at most the box's magnitude. -/
private theorem LinearSys.aux_abs_le_mag {m q : ℕ} {I : Interval (Mat 𝕋 m q)} {X : Mat ℝ m q}
    (h : X ∈ I.toSet) (i : Fin m) (j : Fin q) : |X i j| ≤ toReal (I.magnitudeMat i j) := by
  rw [Interval.magnitudeMat, toReal_maximum, toReal_absolute, toReal_absolute]
  exact abs_le_max_abs_abs (Interval.mem_mat_iff.mp h i j).1 (Interval.mem_mat_iff.mp h i j).2

/-- A matrix within the radius lies in the box. -/
private theorem LinearSys.aux_mem_ballBox {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i))
    {X : Mat ℝ n n} {B : Mat 𝕋 n n × 𝕋}
    (h : ‖Real.MatExp.scaleConj (toRealVec s) (X - toRealMat B.1)‖ ≤ toReal B.2) : -- --- CONCL ---
    X ∈ (LinearSys.step_ballBox s B).toSet := by -- --- PROOF ---
  rw [LinearSys.step_ballBox, Interval.materialiseMat_eq]
  refine Interval.mem_mat_iff.mpr fun i j => ?_
  have hi := hs i
  have hj := hs j
  -- the entry of the similarity is at most its norm
  have hentry := (Real.abs_entry_le_norm
    (Real.MatExp.scaleConj (toRealVec s) (X - toRealMat B.1)) i j).trans h
  have happ : Real.MatExp.scaleConj (toRealVec s) (X - toRealMat B.1) i j
      = (X i j - toReal (B.1 i j)) * toReal (s j) / toReal (s i) := by
    simp [Real.MatExp.scaleConj, Matrix.mul_diagonal, Matrix.diagonal_mul, toRealVec, toRealMat]
    ring
  rw [happ, abs_div, abs_mul, abs_of_pos hj, abs_of_pos hi,
    div_le_iff₀ hi] at hentry
  have hr0 : 0 ≤ toReal B.2 := (norm_nonneg _).trans h
  have hle : |X i j - toReal (B.1 i j)| ≤ toReal (mulUp B.2 (divUp (s i) (s j))) := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (div_le_divUp (s i) (s j) hj) hr0).trans
      (mul_le_mulUp _ _))
    rw [← mul_div_assoc, le_div_iff₀ hj]
    exact hentry
  obtain ⟨h1, h2⟩ := abs_le.1 hle
  exact ⟨(subDown_le_sub _ _).trans (by linarith), le_trans (by linarith) (add_le_addUp _ _)⟩

/-- The hull of `0` and the boxes, with a start: it holds the start and every box. -/
private theorem LinearSys.aux_hull (Is : List (Interval (Mat 𝕋 n n))) : -- --- CONCL ---
    ∀ I₀ : Interval (Mat 𝕋 n n), ∀ X : Mat ℝ n n, (X ∈ I₀.toSet ∨ ∃ I ∈ Is, X ∈ I.toSet) →
      X ∈ (Is.foldl (fun acc I => (⟨fun i j => minimum (acc.inf i j) (I.inf i j),
        fun i j => maximum (acc.sup i j) (I.sup i j)⟩ : Interval (Mat 𝕋 n n)).materialiseMat)
        I₀).toSet := by -- --- PROOF ---
  induction Is with
  | nil => intro I₀ X h; simpa using h
  | cons I Is ih =>
    intro I₀ X h
    rw [List.foldl_cons]
    refine ih _ X ?_
    rw [Interval.materialiseMat_eq]
    rcases h with h | ⟨J, hJ, h⟩
    · -- in the start
      refine Or.inl (Interval.mem_mat_iff.mpr fun i j => ?_)
      have := Interval.mem_mat_iff.mp h i j
      rw [toReal_minimum, toReal_maximum]
      exact ⟨(min_le_left _ _).trans this.1, this.2.trans (le_max_left _ _)⟩
    · rcases List.mem_cons.mp hJ with rfl | hJ
      · refine Or.inl (Interval.mem_mat_iff.mpr fun i j => ?_)
        have := Interval.mem_mat_iff.mp h i j
        rw [toReal_minimum, toReal_maximum]
        exact ⟨(min_le_right _ _).trans this.1, this.2.trans (le_max_right _ _)⟩
      · exact Or.inr ⟨J, hJ, h⟩

/-- The hull holds `0` and the matrices of the boxes. -/
private theorem LinearSys.aux_mem_hullZero {Is : List (Interval (Mat 𝕋 n n))} {X : Mat ℝ n n}
    (h : X = 0 ∨ ∃ I ∈ Is, X ∈ I.toSet) : X ∈ (LinearSys.step_hullZero Is).toSet := by
  refine LinearSys.aux_hull Is _ X (h.imp_left fun h => ?_)
  subst h
  exact Interval.mem_mat_iff.mpr fun i j => by simp [Interval.point, toReal_zero]

/-- A convex combination of two matrices of a box. -/
private theorem LinearSys.aux_convex {I : Interval (Mat 𝕋 n n)} {X Y : Mat ℝ n n} (hX : X ∈ I.toSet)
    (hY : Y ∈ I.toSet) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : -- --- CONCL ---
    (1 - a) • X + a • Y ∈ I.toSet := by -- --- PROOF ---
  refine Interval.mem_mat_iff.mpr fun i j => ?_
  obtain ⟨x1, x2⟩ := Interval.mem_mat_iff.mp hX i j
  obtain ⟨y1, y2⟩ := Interval.mem_mat_iff.mp hY i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  constructor <;> nlinarith

/-- The curvature over the step: a point between two nodes' deviations plus the substep's curvature
carried to the node. -/
private theorem LinearSys.aux_curvature {Fh : Interval (Mat 𝕋 n n)}
    {Es Ds : List (Interval (Mat 𝕋 n n))} {D D' E X : Mat ℝ n n}
    (hD : D = 0 ∨ ∃ I ∈ Ds, D ∈ I.toSet) (hD' : D' = 0 ∨ ∃ I ∈ Ds, D' ∈ I.toSet)
    (hE : ∃ I ∈ Es, E ∈ I.toSet) (hX : X ∈ Fh.toSet) {a : ℝ} (h0 : 0 ≤ a)
    (h1 : a ≤ 1) : -- --- CONCL ---
    ((1 - a) • D + a • D') + E * X
      ∈ (LinearSys.step_substepCurvature Fh Es Ds).toSet := by -- --- PROOF ---
  rw [LinearSys.step_substepCurvature, Interval.materialiseMat_eq]
  refine Interval.matPlus_outer _ _ (LinearSys.aux_convex (LinearSys.aux_mem_hullZero hD)
    (LinearSys.aux_mem_hullZero hD') h0 h1) (LinearSys.aux_mem_hullZero (Or.inr ?_))
  obtain ⟨I, hI, hE⟩ := hE
  exact ⟨_, List.mem_map_of_mem hI, Interval.matMul_outer _ _ hE hX⟩

/-- `X - θ Y` for a fraction between the floats. -/
private theorem LinearSys.aux_minusFraction {q : ℕ} {θ : 𝕋 × 𝕋} {t : ℝ} (h1 : toReal θ.1 ≤ t)
    (h2 : t ≤ toReal θ.2) {X Y : Mat ℝ n q} {I J : Interval (Mat 𝕋 n q)} (hX : X ∈ I.toSet)
    (hY : Y ∈ J.toSet) :
    X + (-t) • Y ∈ (LinearSys.step_minusFraction θ I J).toSet := by
  refine Interval.matPlus_outer _ _ hX (Interval.smul_outer ?_ ?_ _ hY)
  · rw [toReal_neg]; linarith
  · rw [toReal_neg]; linarith

/-- A time of the step as a node and a time of the substep. -/
private theorem LinearSys.aux_split {h τ : ℝ} (hh : 0 < h) {N : ℕ} (hN : 0 < N) (h0 : 0 ≤ τ)
    (h1 : τ ≤ N * h) : -- --- CONCL ---
    ∃ j < N, ∃ σ, 0 ≤ σ ∧ σ ≤ h ∧ τ = j * h + σ := by -- --- PROOF ---
  rcases eq_or_lt_of_le h1 with rfl | h1
  · refine ⟨N - 1, by omega, h, hh.le, le_rfl, ?_⟩
    rw [Nat.cast_sub hN]; push_cast; ring
  · have hq : 0 ≤ τ / h := div_nonneg h0 hh.le
    refine ⟨⌊τ / h⌋₊, (Nat.floor_lt hq).mpr ((div_lt_iff₀ hh).mpr h1), τ - ⌊τ / h⌋₊ * h, ?_, ?_,
      by ring⟩
    · have := (le_div_iff₀ hh).mp (Nat.floor_le hq); linarith
    · have := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (τ / h)); linarith

/-- The substep's input as its first order and a rest within `r`. -/
private theorem LinearSys.aux_firstOrder {R : Set (Vec ℝ n)} (V : List (Interval (Mat 𝕋 n p)))
    (ρ : Vec 𝕋 n) (X : Fin V.length → Mat ℝ n p) (hX : ∀ i, X i ∈ (V[i.1]).toSet)
    (hR : ∀ z ∈ R, ∃ b : Fin V.length → Fin p → ℝ, (∀ i c, |b i c| ≤ 1) ∧ ∃ y : Vec ℝ n,
      (∀ l, |y l| ≤ toReal (ρ l)) ∧ z = (∑ i, X i *ᵥ b i) + y) : -- --- CONCL ---
    ∃ X₀ ∈ (V.headD (Interval.point fun _ _ => FloatOps.zero)).toSet, ∀ z ∈ R,
      ∃ b : Fin p → ℝ, (∀ c, |b c| ≤ 1) ∧ ∃ y : Vec ℝ n, z = X₀ *ᵥ b + y ∧
        ∀ l, |y l| ≤ toReal (V.tail.foldl
          (fun acc X => addUp acc (sumUp fun j => X.magnitudeMat l j))
          (ρ l)) := by -- --- PROOF ---
  -- the fold is at least the start plus the row sums of the members
  have fold : ∀ (W : List (Interval (Mat 𝕋 n p))) (Y : Fin W.length → Mat ℝ n p),
      (∀ i, Y i ∈ (W[i.1]).toSet) → ∀ b : Fin W.length → Fin p → ℝ, (∀ i c, |b i c| ≤ 1) →
      ∀ (l : Fin n) (a : 𝕋) (v : ℝ), |v| ≤ toReal a → |(∑ i, Y i *ᵥ b i) l + v|
        ≤ toReal (W.foldl (fun acc X => addUp acc (sumUp fun j => X.magnitudeMat l j)) a) := by
    intro W
    induction W with
    | nil => intro Y _ b _ l a v hv; simpa using hv
    | cons I W ih =>
      intro Y hY b hb l a v hv
      have hrow : |(Y 0 *ᵥ b 0) l| ≤ toReal (sumUp fun j => I.magnitudeMat l j) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ => ?_).trans
          (sum_le_sumUp _))
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hb 0 c)).trans
          (LinearSys.aux_abs_le_mag (hY 0) l c)
      -- the first member goes into the start
      have h := ih (fun i => Y i.succ) (fun i => hY i.succ) (fun i => b i.succ)
        (fun i => hb i.succ) l (addUp a (sumUp fun j => I.magnitudeMat l j)) ((Y 0 *ᵥ b 0) l + v)
        ((abs_add_le _ _).trans (by linarith [add_le_addUp a (sumUp fun j => I.magnitudeMat l j)]))
      -- the same sum, its first member apart
      rw [List.foldl_cons]
      convert h using 2
      rw [show (∑ i, Y i *ᵥ b i) = Y 0 *ᵥ b 0 + ∑ i : Fin W.length, Y i.succ *ᵥ b i.succ from
        Fin.sum_univ_succ (n := W.length) _]
      simp only [Pi.add_apply]; ring
  cases V with
  | nil =>
    refine ⟨0, Interval.mem_mat_iff.mpr fun i j => by simp [Interval.point, toReal_zero],
      fun z hz => ?_⟩
    obtain ⟨b, -, y, hy, rfl⟩ := hR z hz
    exact ⟨0, fun c => by simp, y, by simp, hy⟩
  | cons I V =>
    refine ⟨X 0, hX 0, fun z hz => ?_⟩
    obtain ⟨b, hb, y, hy, rfl⟩ := hR z hz
    refine ⟨b 0, hb 0, (∑ i : Fin V.length, X i.succ *ᵥ b i.succ) + y, ?_, fun l => ?_⟩
    · rw [show (∑ i, X i *ᵥ b i) = X 0 *ᵥ b 0 + ∑ i : Fin V.length, X i.succ *ᵥ b i.succ from
        Fin.sum_univ_succ (n := V.length) _, add_assoc]
    · exact fold V (fun i => X i.succ) (fun i => hX i.succ) (fun i => b i.succ)
        (fun i => hb i.succ) l (ρ l) (y l) (hy l)

/-- The fold of the rests at the nodes is at least the sum of the members' magnitudes. -/
private theorem LinearSys.aux_foldRest {α : Type} (f : α → Fin n → 𝕋)
    (l : Fin n) : -- --- CONCL ---
    ∀ (Es : List α) (a : Interval (Vec 𝕋 n)) (v : Fin Es.length → ℝ),
      (∀ j, |v j| ≤ toReal (f Es[j.1] l)) → toReal (a.sup l) + |∑ j, v j|
        ≤ toReal ((Es.foldl (fun acc E => (Interval.point fun l => addUp (acc.sup l)
          (f E l)).materialise) a).sup l) := by -- --- PROOF ---
  intro Es
  induction Es with
  | nil => intro a v _; simp
  | cons E Es ih =>
    intro a v hv
    have h := ih ((Interval.point fun l => addUp (a.sup l) (f E l)).materialise)
      (fun j => v j.succ) fun j => hv j.succ
    rw [List.foldl_cons]
    refine le_trans ?_ h
    have h0 := hv 0
    simp only [Interval.materialise_eq, Interval.point]
    rw [show (∑ j, v j) = v 0 + ∑ j : Fin Es.length, v j.succ from
      Fin.sum_univ_succ (n := Es.length) _]
    have h1 := abs_add_le (v 0) (∑ j : Fin Es.length, v j.succ)
    have h2 := add_le_addUp (a.sup l) (f E l)
    simp only [Fin.val_zero, List.getElem_cons_zero] at h0
    linarith

/-- The unit matrix in its point box. -/
private theorem LinearSys.aux_one_mem : (1 : Mat ℝ n n) ∈ (Interval.point fun i j =>
    if i = j then one else FloatOps.zero : Interval (Mat 𝕋 n n)).toSet :=
  Interval.mem_mat_iff.mpr fun i j => by
    simp only [Interval.point, Matrix.one_apply]
    split_ifs <;> simp [toReal_one, toReal_zero]

/-- `∫₀ʰ e^{As} ds` within the radius of its float matrix. -/
private theorem LinearSys.aux_substepIntegral (sys : LinearSys 𝕋 n) {s : Vec 𝕋 n}
    (hs : ∀ i, 0 < toReal (s i)) {h : 𝕋} (hh : 0 < toReal h) {Γ : Mat 𝕋 n n × 𝕋}
    (hΓ : LinearSys.step_substepIntegral sys.A s h = some Γ) : -- --- CONCL ---
    ‖Real.MatExp.scaleConj (toRealVec s) (Real.MatExp.expIntegral (toRealMat sys.A) (toReal h)
      - toRealMat Γ.1)‖ ≤ toReal Γ.2 := by -- --- PROOF ---
  obtain ⟨I, hI, rfl⟩ := Option.map_eq_some_iff.mp hΓ
  have h0 : (0 : Mat ℝ n 1) ∈ (Interval.point fun _ _ => FloatOps.zero :
      Interval (Mat 𝕋 n 1)).toSet :=
    Interval.mem_mat_iff.mpr fun i j => by simp [Interval.point, toReal_zero]
  -- the orders' sum and the remainder
  obtain ⟨-, X, -, hXs, hρ, -⟩ := LinearSys.verifyInputSolutionFloat_mem sys hs hh h0
    LinearSys.aux_one_mem I (Option.mem_def.mpr hI)
  refine MatExp.norm_scaleConj_le_scaledNormUpFloat hs _ (MatExp.abs_sub_sup_le_width ?_)
  rw [Interval.materialiseMat_eq]
  refine Interval.mem_mat_iff.mpr fun i j => ?_
  obtain ⟨h2, h3⟩ := Interval.mem_mat_iff.mp hXs i j
  have h4 := (Finset.single_le_sum (f := fun c => |(Real.MatExp.expIntegral (toRealMat sys.A)
    (toReal h) * 1) i c - (∑ k, X k) i c|) (fun c _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (hρ i)
  simp only [Matrix.mul_one] at h4
  obtain ⟨h5, h6⟩ := abs_le.1 h4
  exact ⟨(subDown_le_sub _ _).trans (by linarith), le_trans (by linarith) (add_le_addUp _ _)⟩

/-- The exponential of a node in the boxes of the nodes. -/
private theorem LinearSys.aux_node_exp {A : Mat ℝ n n} {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i))
    {Δ h : ℝ} {T : List (LinearSys.SubstepNode 𝕋 n)}
    (hnode : ∀ (j : ℕ) (hj : j < T.length), LinearSys.IsSubstepNode A (toRealVec s) Δ (j * h) T[j])
    (j : ℕ) (hj : j < T.length) :
    ∃ I ∈ T.map (fun N => LinearSys.step_ballBox s N.E), exp ((j * h) • A) ∈ I.toSet :=
  ⟨_, List.mem_map_of_mem (List.getElem_mem hj), LinearSys.aux_mem_ballBox hs (hnode j hj).1⟩

/-- `e^{A(a+b)} = e^{Aa} e^{Ab}`. -/
private theorem LinearSys.aux_exp_add (A : Mat ℝ n n) (a b : ℝ) :
    exp ((a + b) • A) = exp (a • A) * exp (b • A) := by
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left a).smul_right b)]

/-- `∫₀^{a+b} e^{As} ds = ∫₀ᵃ e^{As} ds + e^{Aa} ∫₀ᵇ e^{As} ds`. -/
private theorem LinearSys.aux_integral_add (A : Mat ℝ n n) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : -- --- CONCL ---
    Real.MatExp.expIntegral A (a + b)
      = Real.MatExp.expIntegral A a + exp (a • A)
        * Real.MatExp.expIntegral A b := by -- --- PROOF ---
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [add_comm a b, Real.MatExp.expIntegral_add_mulVec A _ hb ha, Matrix.add_mulVec,
    Matrix.mulVec_mulVec, add_comm]

/-- The curvature of the state over the step. -/
private theorem LinearSys.aux_state {A : Mat ℝ n n} {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i))
    {Δ h : ℝ} (hh : 0 < h) {T : List (LinearSys.SubstepNode 𝕋 n)} (hT0 : 0 < T.length)
    (hNT : (T.length : ℝ) * h = Δ)
    (hnode : ∀ (j : ℕ) (hj : j < T.length), LinearSys.IsSubstepNode A (toRealVec s) Δ (j * h) T[j])
    {E Fh : Interval (Mat 𝕋 n n)} (hE : exp (Δ • A) ∈ E.toSet)
    (hF : ∀ σ, 0 ≤ σ → σ ≤ h → exp (σ • A) - 1 - (σ / h) • (exp (h • A) - 1) ∈ Fh.toSet) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ Δ) : -- --- CONCL ---
    exp (t • A) - 1 - (t / Δ) • (exp (Δ • A) - 1)
      ∈ (LinearSys.step_substepCurvature Fh (T.map fun N => LinearSys.step_ballBox s N.E)
        (T.map fun N => LinearSys.step_minusFraction N.θ (Interval.matPlus
          (LinearSys.step_ballBox s N.E) (Interval.smul (neg (subUp one N.θ.1))
            (neg (subDown one N.θ.2)) (Interval.point fun i j => if i = j then one
              else FloatOps.zero))) E)).toSet := by -- --- PROOF ---
  have hΔ : 0 < Δ := by rw [← hNT]; positivity
  obtain ⟨j, hj, σ, h0, h1, rfl⟩ := LinearSys.aux_split hh hT0 ht0 (by rw [hNT]; exact ht1)
  -- the deviation of a node from the chord, zero at the end
  have hdev : ∀ i ≤ T.length, exp ((i * h) • A) - 1 - ((i * h) / Δ) • (exp (Δ • A) - 1) = 0 ∨
      ∃ I ∈ T.map (fun N => LinearSys.step_minusFraction N.θ (Interval.matPlus
          (LinearSys.step_ballBox s N.E) (Interval.smul (neg (subUp one N.θ.1))
            (neg (subDown one N.θ.2)) (Interval.point fun i j => if i = j then one
              else FloatOps.zero))) E),
        exp ((i * h) • A) - 1 - ((i * h) / Δ) • (exp (Δ • A) - 1) ∈ I.toSet := by
    intro i hi
    rcases Nat.lt_or_ge i T.length with hi' | hi'
    · -- the boxes of the node, `1 - θ` between the rounded floats
      right
      obtain ⟨hE1, -, h2, h3⟩ := hnode i hi'
      refine ⟨_, List.mem_map_of_mem (List.getElem_mem hi'), ?_⟩
      have hs1 := sub_le_subUp (one : 𝕋) (T[i]).θ.1
      have hs2 := subDown_le_sub (one : 𝕋) (T[i]).θ.2
      rw [toReal_one] at hs1 hs2
      have := LinearSys.aux_minusFraction h2 h3 (Interval.matPlus_outer _ _
        (LinearSys.aux_mem_ballBox hs hE1) (Interval.smul_outer (c := -(1 - (i * h) / Δ))
          (show toReal (FloatOps.neg (CORALean.Float.subUp FloatOps.one (T[i]).θ.1)) ≤ _ by
            rw [toReal_neg]; linarith)
          (show _ ≤ toReal (FloatOps.neg (CORALean.Float.subDown FloatOps.one (T[i]).θ.2)) by
            rw [toReal_neg]; linarith) _ LinearSys.aux_one_mem)) hE
      convert this using 1
      module
    · left
      rw [show i = T.length by omega, hNT, div_self hΔ.ne', one_smul, sub_self]
  have := LinearSys.aux_curvature (hdev j hj.le) (hdev (j + 1) hj)
    (LinearSys.aux_node_exp hs hnode j hj) (hF σ h0 h1) (div_nonneg h0 hh.le)
    ((div_le_one hh).mpr h1)
  convert this using 1
  -- the chord of the step through the nodes
  rw [LinearSys.aux_exp_add, show ((j + 1 : ℕ) : ℝ) * h = j * h + h by push_cast; ring,
    LinearSys.aux_exp_add A (j * h) h]
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one]
  match_scalars <;> field_simp <;> ring

/-- The curvature of the integral over the step. -/
private theorem LinearSys.aux_integral {A : Mat ℝ n n} {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i))
    {Δ h : ℝ} (hh : 0 < h) {T : List (LinearSys.SubstepNode 𝕋 n)} (hT0 : 0 < T.length)
    (hNT : (T.length : ℝ) * h = Δ)
    (hnode : ∀ (j : ℕ) (hj : j < T.length), LinearSys.IsSubstepNode A (toRealVec s) Δ (j * h) T[j])
    {Γ Gh : Interval (Mat 𝕋 n n)} (hΓ : Real.MatExp.expIntegral A Δ ∈ Γ.toSet)
    (hG : ∀ σ, 0 ≤ σ → σ ≤ h → Real.MatExp.expIntegral A σ - (σ / h) • Real.MatExp.expIntegral A h
      ∈ Gh.toSet) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Δ) : -- --- CONCL ---
    Real.MatExp.expIntegral A t - (t / Δ) • Real.MatExp.expIntegral A Δ
      ∈ (LinearSys.step_substepCurvature Gh (T.map fun N => LinearSys.step_ballBox s N.E)
        (T.map fun N => LinearSys.step_minusFraction N.θ (LinearSys.step_ballBox s N.Γ)
          Γ)).toSet := by -- --- PROOF ---
  have hΔ : 0 < Δ := by rw [← hNT]; positivity
  obtain ⟨j, hj, σ, h0, h1, rfl⟩ := LinearSys.aux_split hh hT0 ht0 (by rw [hNT]; exact ht1)
  -- the deviation of a node from the chord, zero at the end
  have hdev : ∀ i ≤ T.length, Real.MatExp.expIntegral A (i * h)
      - ((i * h) / Δ) • Real.MatExp.expIntegral A Δ = 0 ∨
      ∃ I ∈ T.map (fun N => LinearSys.step_minusFraction N.θ (LinearSys.step_ballBox s N.Γ) Γ),
        Real.MatExp.expIntegral A (i * h) - ((i * h) / Δ) • Real.MatExp.expIntegral A Δ
          ∈ I.toSet := by
    intro i hi
    rcases Nat.lt_or_ge i T.length with hi' | hi'
    · right
      obtain ⟨-, hΓ1, h2, h3⟩ := hnode i hi'
      refine ⟨_, List.mem_map_of_mem (List.getElem_mem hi'), ?_⟩
      have := LinearSys.aux_minusFraction h2 h3 (LinearSys.aux_mem_ballBox hs hΓ1) hΓ
      rwa [neg_smul, ← sub_eq_add_neg] at this
    · left
      rw [show i = T.length by omega, hNT, div_self hΔ.ne', one_smul, sub_self]
  have := LinearSys.aux_curvature (hdev j hj.le) (hdev (j + 1) hj)
    (LinearSys.aux_node_exp hs hnode j hj) (hG σ h0 h1) (div_nonneg h0 hh.le)
    ((div_le_one hh).mpr h1)
  -- the chord of the step through the nodes
  convert this using 1
  rw [LinearSys.aux_integral_add A (by positivity) h0,
    show ((j + 1 : ℕ) : ℝ) * h = j * h + h by push_cast; ring,
    LinearSys.aux_integral_add A (by positivity) hh.le, Matrix.mul_sub, Matrix.mul_smul]
  match_scalars <;> field_simp <;> ring

/-- What the substep at a node differs from the mean, within the float rest. -/
private theorem LinearSys.aux_rest {E : Interval (Mat 𝕋 n n)} {X₀ Xc : Interval (Mat 𝕋 n p)}
    {r : Vec 𝕋 n} {Er : Mat ℝ n n} {X Y : Mat ℝ n p} (hE : Er ∈ E.toSet) (hX : X ∈ X₀.toSet)
    (hY : Y ∈ Xc.toSet) {b : Vec ℝ p} (hb : ∀ c, |b c| ≤ 1) {y : Vec ℝ n}
    (hy : ∀ l, |y l| ≤ toReal (r l)) (l : Fin n) : -- --- CONCL ---
    |((Er * X + Y) *ᵥ b + Er *ᵥ y) l|
      ≤ toReal (LinearSys.step_substepRest E X₀ Xc r l) := by -- --- PROOF ---
  have hR := Interval.matPlus_outer _ _ (Interval.matMul_outer _ _ hE hX) hY
  refine (abs_add_le _ _).trans ((add_le_add ?_ ?_).trans (add_le_addUp _ _))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ => ?_).trans
      (sum_le_sumUp _))
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb c)).trans (LinearSys.aux_abs_le_mag hR l c)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans
      (sum_le_sumUp _))
    rw [abs_mul]
    have h1 := LinearSys.aux_abs_le_mag hE l m
    exact (mul_le_mul h1 (hy m) (abs_nonneg _) ((abs_nonneg _).trans h1)).trans (mul_le_mulUp _ _)

/-- The varying input over the step: `N` times the mean of the coefficients on `Xm`, and a rest
within the fold of the nodes' rests `f`. -/
private theorem LinearSys.aux_input (sys : LinearSys 𝕋 n) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 0 < N)
    {Mr Xm X₀ : Mat ℝ n p} {R : Vec ℝ n}
    (hfirst : ∀ z ∈ sys.inputReach (S := ExactSet) ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) h,
      ∃ b : Fin p → ℝ, (∀ c, |b c| ≤ 1) ∧ ∃ y : Vec ℝ n, z = X₀ *ᵥ b + y ∧
        ∀ l, |y l| ≤ R l) : -- --- CONCL ---
    ∀ z ∈ sys.inputReach (S := ExactSet) ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) (N * h),
      ∃ b : Fin N → Fin p → ℝ, (∀ j c, |b j c| ≤ 1) ∧ ∃ y : Fin N → Vec ℝ n,
        (∀ j l, |y j l| ≤ R l) ∧ ∃ β : Fin p → ℝ, (∀ c, |β c| ≤ 1) ∧
          z = Xm *ᵥ β + ∑ j : Fin N, ((exp ((j.1 * h) • toRealMat sys.A) * X₀
            + (-(N : ℝ)⁻¹) • Xm) *ᵥ b j + exp ((j.1 * h) • toRealMat sys.A)
              *ᵥ y j) := by -- --- PROOF ---
  intro z hz
  have hcont : Continuous fun β : Vec ℝ p => Mr *ᵥ β :=
    Continuous.matrix_mulVec continuous_const continuous_id
  have hbdd := (isCompact_Icc (a := (-1 : Vec ℝ p)) (b := 1)).image hcont |>.isBounded
  have hne : ((fun β : Vec ℝ p => Mr *ᵥ β) '' Set.Icc (-1) 1).Nonempty :=
    ⟨_, 0, ⟨fun i => by simp, fun i => by simp⟩, rfl⟩
  obtain ⟨zs, hzs, rfl⟩ := (sys.mem_inputReach_iff_sum hh.le hbdd hne N z).mp hz
  choose b hb y hzy hy using fun j : Fin N => hfirst (zs j) (hzs j j.2)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨b, hb, y, hy, fun c => (N : ℝ)⁻¹ * ∑ j, b j c, fun c => ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (inv_pos.mpr hN'), inv_mul_le_iff₀ hN', mul_one]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hb j c).trans ?_)
    simp
  · -- the mean's part of every substep
    have hm : Xm *ᵥ (fun c => (N : ℝ)⁻¹ * ∑ j, b j c)
        = ∑ j : Fin N, ((N : ℝ)⁻¹ • Xm) *ᵥ b j := by
      rw [← Matrix.mulVec_sum, Matrix.smul_mulVec, ← Matrix.mulVec_smul]
      congr 1
      funext c
      simp [Finset.sum_apply]
    rw [hm, ← Finset.sum_add_distrib, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hzy j, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_mulVec, neg_smul,
      Matrix.neg_mulVec]
    abel

omit [SoundFloatArithmetic 𝕋] in
/-- The parts of returned enclosures. -/
private theorem LinearSys.aux_unfold {A : Mat 𝕋 n n} {s : Vec 𝕋 n} {u₀ : Interval (Mat 𝕋 n 1)}
    {MU : Interval (Mat 𝕋 n p)} {Δt : 𝕋} {full speed : Bool} {L : LinearSys.VerifyZonoLevel 𝕋 n p}
    (hL : LinearSys.verifyZonoLevelSubstepsFloat A s u₀ MU Δt full speed
      = some L) : -- --- CONCL ---
    ltStrict (FloatOps.zero : 𝕋) Δt = true ∧ ∃ k L₀ S Γh T τ,
      LinearSys.verifyZonoLevelFloat A s u₀ MU (halfPow k Δt) true true = some L₀ ∧
      L₀.speed = some S ∧ LinearSys.step_substepIntegral A s (halfPow k Δt) = some Γh ∧
      LinearSys.substepNodesFloat A s Δt k
        ((Interval.point L₀.D).materialiseMat.sup, L₀.r) Γh k = some (T, τ) ∧
      ∃ G, G = LinearSys.step_substepCurvature S.G.materialiseMat
          (T.map fun N => LinearSys.step_ballBox s N.E) (T.map fun N =>
            LinearSys.step_minusFraction N.θ (LinearSys.step_ballBox s N.Γ)
              (LinearSys.step_ballBox s τ.Γ)) ∧
      ∃ F, (full = true → F = LinearSys.step_substepCurvature L₀.F.materialiseMat
          (T.map fun N => LinearSys.step_ballBox s N.E) (T.map fun N =>
            LinearSys.step_minusFraction N.θ (Interval.matPlus (LinearSys.step_ballBox s N.E)
              (Interval.smul (neg (subUp one N.θ.1)) (neg (subDown one N.θ.2))
                (Interval.point fun i j => if i = j then one else FloatOps.zero)))
              (LinearSys.step_ballBox s τ.E))) ∧
      L = ⟨Δt, τ.E.1, τ.E.2, LinearSys.step_substepInput k L₀.I
        (T.map fun N => LinearSys.step_ballBox s N.E) (LinearSys.step_ballBox s τ.Γ) u₀ MU,
        (Interval.matMul G u₀).materialiseMat, F,
        if full && speed then some ⟨A, u₀, G⟩ else none⟩ := by -- --- PROOF ---
  unfold LinearSys.verifyZonoLevelSubstepsFloat at hL
  split at hL
  · cases hL
  rename_i hpos
  obtain ⟨k, -, hL⟩ := Option.bind_eq_some_iff.mp hL
  obtain ⟨L₀, hL₀, hL⟩ := Option.bind_eq_some_iff.mp hL
  obtain ⟨S, hS, hL⟩ := Option.bind_eq_some_iff.mp hL
  obtain ⟨Γh, hΓh, hL⟩ := Option.bind_eq_some_iff.mp hL
  obtain ⟨⟨T, τ⟩, hT, hL⟩ := Option.bind_eq_some_iff.mp hL
  exact ⟨by simpa using hpos, k, L₀, S, Γh, T, τ, hL₀, hS, hΓh, hT, _, rfl, _,
    fun h => if_pos h, (Option.some.inj hL).symm⟩

/-- The varying input over the step in the boxes of the level. -/
private theorem LinearSys.aux_varying (sys : LinearSys 𝕋 n) {s : Vec 𝕋 n}
    (hs : ∀ i, 0 < toReal (s i)) {Δ h : ℝ} (hh : 0 < h) {T : List (LinearSys.SubstepNode 𝕋 n)}
    {k : ℕ} (hlen : T.length = 2 ^ k) (hNT : (T.length : ℝ) * h = Δ)
    (hnode : ∀ (j : ℕ) (hj : j < T.length),
      LinearSys.IsSubstepNode (toRealMat sys.A) (toRealVec s) Δ (j * h) T[j])
    {Γ : Interval (Mat 𝕋 n n)} {u₀ : Interval (Mat 𝕋 n 1)} {MU : Interval (Mat 𝕋 n p)}
    {Mr Xm : Mat ℝ n p} (hXm : Xm ∈ (Interval.matMul Γ MU).toSet)
    {I : LinearSys.VerifyInputSolution 𝕋 n p} {X : Fin I.V.length → Mat ℝ n p}
    (hX : ∀ i, X i ∈ (I.V[i.1]).toSet)
    (hin : ∀ z ∈ sys.inputReach (S := ExactSet) ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) h,
      ∃ b : Fin I.V.length → Fin p → ℝ, (∀ i c, |b i c| ≤ 1) ∧ ∃ y : Vec ℝ n,
        (∀ l, |y l| ≤ toReal (I.ρ l)) ∧ z = (∑ i, X i *ᵥ b i) + y) : -- --- CONCL ---
    ∀ z ∈ sys.inputReach (S := ExactSet) ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) Δ,
      ∃ b : Fin p → ℝ, (∀ c, |b c| ≤ 1) ∧ ∃ y : Vec ℝ n, (∀ l, |y l| ≤
        toReal ((LinearSys.step_substepInput k I (T.map fun N => LinearSys.step_ballBox s N.E) Γ u₀
          MU).ρ l)) ∧ z = Xm *ᵥ b + y := by -- --- PROOF ---
  intro z hz
  obtain ⟨X₀, hX₀, hfirst⟩ := LinearSys.aux_firstOrder I.V I.ρ X hX hin
  rw [← hNT] at hz
  obtain ⟨b, hb, y, hy, β, hβ, rfl⟩ := LinearSys.aux_input sys hh
    (Nat.lt_of_lt_of_eq (Nat.two_pow_pos k) hlen.symm)
    (Xm := Xm) hfirst z hz
  refine ⟨β, hβ, _, fun l => ?_, rfl⟩
  have hc : toReal (neg (halfPow k (one : 𝕋))) = -(T.length : ℝ)⁻¹ := by
    rw [toReal_neg, toReal_halfPow, toReal_one, hlen]; push_cast; ring
  have hXc := Interval.smul_outer (le_of_eq hc) (le_of_eq hc.symm) _ hXm
  -- the rests, node by node
  set f : LinearSys.SubstepNode 𝕋 n → Fin n → 𝕋 := fun N l => LinearSys.step_substepRest
    (LinearSys.step_ballBox s N.E) (I.V.headD (Interval.point fun _ _ => FloatOps.zero))
    (Interval.smul (neg (halfPow k one)) (neg (halfPow k one)) (Interval.matMul Γ MU))
    (fun l => I.V.tail.foldl (fun acc X => addUp acc (sumUp fun j => X.magnitudeMat l j)) (I.ρ l))
    l with hf
  have hv : ∀ j : Fin T.length, |((exp ((j.1 * h) • toRealMat sys.A) * X₀
      + (-(T.length : ℝ)⁻¹) • Xm) *ᵥ b j + exp ((j.1 * h) • toRealMat sys.A) *ᵥ y j) l|
      ≤ toReal (f T[j.1] l) := fun j => LinearSys.aux_rest
        (LinearSys.aux_mem_ballBox hs (hnode j.1 j.2).1) hX₀ hXc (hb j) (hy j) l
  have h := LinearSys.aux_foldRest f l T (Interval.point fun _ => FloatOps.zero) _ hv
  rw [show toReal ((Interval.point fun _ : Fin n => (FloatOps.zero : 𝕋)).sup l) = 0 from
    toReal_zero, zero_add] at h
  rw [Finset.sum_apply]
  simp only [LinearSys.step_substepInput, Interval.materialiseMat_eq, Interval.materialise_eq,
    List.foldl_map] at h ⊢
  exact h

/-- The level assembled from the enclosures of the substep and the nodes. -/
private theorem LinearSys.aux_level (sys : LinearSys 𝕋 n) {s : Vec 𝕋 n}
    (hs : ∀ i, 0 < toReal (s i)) {u₀ : Interval (Mat 𝕋 n 1)} {MU : Interval (Mat 𝕋 n p)}
    {u0r : Mat ℝ n 1} (hu : u0r ∈ u₀.toSet) {Mr : Mat ℝ n p} (hM : Mr ∈ MU.toSet) {Δt : 𝕋}
    {full : Bool} {h : ℝ} (hh : 0 < h) {k : ℕ} {T : List (LinearSys.SubstepNode 𝕋 n)}
    {τ : LinearSys.SubstepNode 𝕋 n} (hlen : T.length = 2 ^ k) (hNT : (T.length : ℝ) * h = toReal Δt)
    (hnode : ∀ (j : ℕ) (hj : j < T.length),
      LinearSys.IsSubstepNode (toRealMat sys.A) (toRealVec s) (toReal Δt) (j * h) T[j])
    (hend : LinearSys.IsSubstepNode (toRealMat sys.A) (toRealVec s) (toReal Δt) (toReal Δt) τ)
    {I : LinearSys.VerifyInputSolution 𝕋 n p} {X : Fin I.V.length → Mat ℝ n p}
    (hX : ∀ i, X i ∈ (I.V[i.1]).toSet)
    (hin : ∀ z ∈ sys.inputReach (S := ExactSet) ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) h,
      ∃ b : Fin I.V.length → Fin p → ℝ, (∀ i c, |b i c| ≤ 1) ∧ ∃ y : Vec ℝ n,
        (∀ l, |y l| ≤ toReal (I.ρ l)) ∧ z = (∑ i, X i *ᵥ b i) + y)
    {F G : Interval (Mat 𝕋 n n)}
    (hG : ∀ t, 0 ≤ t → t ≤ toReal Δt → Real.MatExp.expIntegral (toRealMat sys.A) t
      - (t / toReal Δt) • Real.MatExp.expIntegral (toRealMat sys.A) (toReal Δt) ∈ G.toSet)
    (hF : full = true → ∀ t, 0 ≤ t → t ≤ toReal Δt → exp (t • toRealMat sys.A) - 1
      - (t / toReal Δt) • (exp (toReal Δt • toRealMat sys.A) - 1) ∈ F.toSet)
    (speed : Bool) : -- --- CONCL ---
    sys.IsVerifyZonoLevel (toRealVec s) u0r Mr full ⟨Δt, τ.E.1, τ.E.2,
      LinearSys.step_substepInput k I (T.map fun N => LinearSys.step_ballBox s N.E)
        (LinearSys.step_ballBox s τ.Γ) u₀ MU, (Interval.matMul G u₀).materialiseMat, F,
      if full && speed then some ⟨sys.A, u₀, G⟩ else none⟩ := by -- --- PROOF ---
  have hΔ : 0 < toReal Δt := by
    rw [← hNT, hlen]; positivity
  have hΓb := LinearSys.aux_mem_ballBox hs hend.2.1
  have hXm := Interval.matMul_outer _ _ hΓb hM
  refine ⟨hΔ, hend.1, ⟨?_, fun _ => Real.MatExp.expIntegral (toRealMat sys.A) (toReal Δt) * Mr,
    fun i => ?_, fun z hz => ?_⟩, fun t h0 h1 => ?_, hF, fun S' hS' => ?_⟩
  · simp only [LinearSys.step_substepInput, Interval.materialiseMat_eq]
    exact Interval.matMul_outer _ _ hΓb hu
  · have hi : i.1 = 0 := Nat.lt_one_iff.mp i.2
    simp only [LinearSys.step_substepInput, Interval.materialiseMat_eq, hi,
      List.getElem_cons_zero]
    exact hXm
  · -- the varying input, one matrix of generators
    obtain ⟨b, hb, y, hy, rfl⟩ := LinearSys.aux_varying sys hs hh hlen hNT hnode (u₀ := u₀) hXm hX
      hin z hz
    exact ⟨fun _ => b, fun _ => hb, y, hy, by
      rw [← Fin.sum_univ_one (fun _ : Fin 1 => _ *ᵥ b)]; rfl⟩
  · rw [Interval.materialiseMat_eq]
    exact Interval.matMul_outer _ _ (hG t h0 h1) hu
  · dsimp only at hS'
    split at hS'
    · obtain rfl := Option.some.inj (Option.mem_def.mp hS')
      exact ⟨rfl, hu, hG⟩
    · cases hS'


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.verifyZonoLevelSubstepsFloat_sound (sys : LinearSys 𝕋 n) {s : Vec 𝕋 n}
    (hs : ∀ i, 0 < toReal (s i)) {u₀ : Interval (Mat 𝕋 n 1)} {MU : Interval (Mat 𝕋 n p)}
    {u0r : Mat ℝ n 1} (hu : u0r ∈ u₀.toSet) {Mr : Mat ℝ n p} (hM : Mr ∈ MU.toSet) (Δt : 𝕋)
    (full speed : Bool) : -- --- CONCL ---
    ∀ L ∈ LinearSys.verifyZonoLevelSubstepsFloat sys.A s u₀ MU Δt full speed,
      L.Δt = Δt ∧ sys.IsVerifyZonoLevel (toRealVec s) u0r Mr full L := by -- --- PROOF ---
  intro L hL
  -- 1. the substep, its enclosures, the nodes
  obtain ⟨hpos, k, L₀, S, Γh, T, τ, hL₀, hS, hΓh, hT, G, hGdef, F, hFdef, rfl⟩ :=
    LinearSys.aux_unfold (Option.mem_def.mp hL)
  clear hL
  simp only [Interval.materialiseMat_eq] at hT hGdef hFdef
  have hΔ : 0 < toReal Δt := by
    have := toReal_lt_of_ltStrict hpos
    rwa [toReal_zero] at this
  have hhk : toReal (halfPow k Δt) = toReal Δt / 2 ^ k := toReal_halfPow k Δt
  have hh : 0 < toReal Δt / 2 ^ k := by positivity
  obtain ⟨hLΔ, hLv⟩ := LinearSys.verifyZonoLevelFloat_sound sys hs hu hM (halfPow k Δt) true true L₀
    (Option.mem_def.mpr hL₀)
  obtain ⟨-, hD, ⟨-, X, hX, hin⟩, -, hF, hsp⟩ := hLv
  rw [hLΔ, hhk] at hD hF hsp hin
  obtain ⟨-, -, hG⟩ := hsp S (Option.mem_def.mpr hS)
  have hΓ := LinearSys.aux_substepIntegral sys hs (by rw [hhk]; exact hh) hΓh
  rw [hhk] at hΓ
  obtain ⟨hlen, hnode, hend⟩ := LinearSys.substepNodesFloat_sound sys.A hs hΔ
    (E := (L₀.D, L₀.r)) (Γ := Γh) hD hΓ k le_rfl (T, τ) (Option.mem_def.mpr hT)
  replace hlen : T.length = 2 ^ k := hlen
  -- the end of the step
  have hNh : (2 : ℝ) ^ k * (toReal Δt / 2 ^ k) = toReal Δt := by field_simp
  have hNT : (T.length : ℝ) * (toReal Δt / 2 ^ k) = toReal Δt := by
    rw [hlen]; push_cast; exact hNh
  have hT0 : 0 < T.length := Nat.lt_of_lt_of_eq (Nat.two_pow_pos k) hlen.symm
  rw [hNh] at hend
  -- 2. the curvatures over the step, then the level
  refine ⟨rfl, LinearSys.aux_level sys hs hu hM hh hlen hNT hnode hend hX hin (fun t h0 h1 => ?_)
    (fun hf t h0 h1 => ?_) speed⟩
  · rw [hGdef]
    exact LinearSys.aux_integral hs hh hT0 hNT hnode (LinearSys.aux_mem_ballBox hs hend.2.1) hG
      h0 h1
  · rw [hFdef hf]
    exact LinearSys.aux_state hs hh hT0 hNT hnode (LinearSys.aux_mem_ballBox hs hend.1) (hF rfl)
      h0 h1

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
