module

public import CORALean.Specification.STL.Definitions.TreeHasBoundsIn
public import CORALean.Specification.STL.Operations.TreeMap
public import CORALean.Specification.STL.Theorems.Basic
public import CORALean.Specification.STL.Theorems.TreeScaleTimeFloatSat

@[expose] public section

/-!
# A trace in steps that satisfies the formula on whole time steps satisfies the formula

CORA.cpp's `sampled_time` moves the windows of a formula to multiples of `dt` and counts them in
steps (`STL.Tree.scaleTimeFloat` with `unit = 1`). The trace in steps is the trace read at `s dt`.

## Inputs
* `tol` – the tolerance of a whole number of steps
* `dt` – time step
* `nnf` – whether to take the negation normal form first
* `N` – the largest number of steps
* `φ` – formula
* `ξ` – trace

## Hypotheses
* `hdt` – the time step is positive
* `hx` – the step counting of every bound is exact
* `hb` – every bound lies between `0` and `N` steps
* `htime` – a whole number of at most `N` steps is stored exactly
* `h` – the trace in steps satisfies the formula in steps

## Conclusion
* the trace satisfies the formula
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic
open scoped NNReal

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-! Scaling every time bound is scaling the time of the trace. -/

/-- An expression keeps its value under the identity on numbers. -/
private theorem aux_expr_map_id (e : STL.Expr ℝ n) : e.map id = e := by
  induction e <;> simp_all [STL.Expr.map]

/-- The witnesses of an until over a scaled window are the scaled witnesses. -/
private theorem aux_until_scale {c : ℝ≥0} (hc : 0 < c) (a b : ℝ≥0)
    (P Q P' Q' : (ℝ≥0 → Fin n → ℝ) → Prop) (ξ : ℝ≥0 → Fin n → ℝ)
    (hP : ∀ t, P' (Time.shift ξ (t * c)) ↔ P (Time.shift (fun s => ξ (s * c)) t))
    (hQ : ∀ t, Q' (Time.shift ξ (t * c)) ↔ Q (Time.shift (fun s => ξ (s * c)) t)) : -- --- CONCL ---
    STL.Tree.HasUntilWitness (a * c) (b * c) P' Q' ξ ↔
      STL.Tree.HasUntilWitness a b P Q (fun s => ξ (s * c)) := by -- --- PROOF ---
  have hmul : ∀ t : ℝ≥0, t / c * c = t := fun t => div_mul_cancel₀ t hc.ne'
  constructor
  · rintro ⟨t, h1, h2, h3, h4⟩
    refine ⟨t / c, (le_div_iff₀ hc).2 h1, (div_le_iff₀ hc).2 h2, (hQ _).1 (by rwa [hmul]), ?_⟩
    exact fun t' ht' => (hP _).1 (h4 _ ((lt_div_iff₀ hc).1 ht'))
  · rintro ⟨t, h1, h2, h3, h4⟩
    refine ⟨t * c, mul_le_mul_left h1 c, mul_le_mul_left h2 c, (hQ _).2 h3, fun t' ht' => ?_⟩
    rw [← hmul t']
    exact (hP _).2 (h4 _ ((div_lt_iff₀ hc).2 ht'))

/-- Shifting the scaled trace. -/
private theorem aux_shift_scale (c : ℝ≥0) (ξ : ℝ≥0 → Fin n → ℝ) (t : ℝ≥0) :
    (fun s => Time.shift ξ (t * c) (s * c)) = Time.shift (fun s => ξ (s * c)) t := by
  funext s
  simp [Time.shift, add_mul]


-- witnesses of the scaled until are those of the trace at `t / c`
/-- Scaling every time bound is scaling the time of the trace. -/
private theorem aux_sat_mapTime {c : ℝ≥0} (hc : 0 < c) (φ : STL.Tree ℝ≥0 ℝ n)
    (ξ : ℝ≥0 → Fin n → ℝ) : -- --- CONCL ---
    (φ.map (· * c) id).Satisfies ξ ↔ φ.Satisfies (fun s => ξ (s * c)) := by -- --- PROOF ---
  induction φ generalizing ξ with
  | tt | ff => exact Iff.rfl
  | cmp op e₁ e₂ => simp [STL.Tree.map, STL.Tree.Satisfies, aux_expr_map_id]
  | not φ ih => exact not_congr (ih ξ)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ ξ) (ih₂ ξ)
  | or φ ψ ih₁ ih₂ => exact or_congr (ih₁ ξ) (ih₂ ξ)
  | «until» a b φ ψ ih₁ ih₂ =>
    refine aux_until_scale hc a b _ _ _ _ ξ (fun t => ?_) (fun t => ?_)
    · rw [ih₁, aux_shift_scale]
    · rw [ih₂, aux_shift_scale]
  | release a b φ ψ ih₁ ih₂ =>
    refine not_congr (aux_until_scale hc a b _ _ _ _ ξ (fun t => ?_) (fun t => ?_))
    -- the operands, at the scaled times
    · rw [ih₁, aux_shift_scale]
    · rw [ih₂, aux_shift_scale]
  | «finally» a b φ ih =>
    refine aux_until_scale hc a b _ _ _ _ ξ (fun _ => Iff.rfl) (fun t => ?_)
    rw [ih, aux_shift_scale]
  | globally a b φ ih =>
    refine not_congr (aux_until_scale hc a b _ _ _ _ ξ (fun _ => Iff.rfl) (fun t => ?_))
    rw [ih, aux_shift_scale]
  | next a φ ih =>
    change (φ.map (· * c) id).Satisfies (Time.shift ξ (a * c)) ↔
      φ.Satisfies (Time.shift (fun s => ξ (s * c)) a)
    rw [ih, aux_shift_scale]

/-! The windows in steps are the windows on the multiples of `dt`, divided by `dt`. -/

omit [ExactLe 𝕋] in
/-- The floor, the ceiling and, for a whole count, the rounded count of a bound are whole numbers
of at most `N` steps next to the quotient. -/
private theorem aux_counts_in {N : ℕ} {tol dt t : 𝕋} (hdt : 0 < toReal dt)
    (ht : STL.IsExactStepBound tol dt t) (ht' : (0 ≤ toReal t ∧ toReal t ≤ N * toReal dt)) (k : ℤ)
    (hk : k = ⌊ToRat.toRat (STL.step_stepCount dt t)⌋ ∨
      k = ⌈ToRat.toRat (STL.step_stepCount dt t)⌉ ∨
      (STL.step_stepWhole tol (STL.step_stepCount dt t) = true ∧
        k = STL.step_stepRound (STL.step_stepCount dt t))) : -- --- CONCL ---
    (0 ≤ k ∧ k ≤ N) ∧ |(k : ℝ) - toReal (mulUp (divUp one dt) t)| < 1 := by -- --- PROOF ---
  change _ ∧ |(k : ℝ) - toReal (STL.step_stepCount dt t)| < 1
  set q := ToRat.toRat (STL.step_stepCount dt t) with hqdef
  have hqr : ((q : ℚ) : ℝ) = toReal (STL.step_stepCount dt t) := ToRat.toReal_toRat _
  have hq : ((q : ℚ) : ℝ) = toReal t / toReal dt := hqr.trans ht.count
  have h0 : (0 : ℚ) ≤ q := by
    have : (0 : ℝ) ≤ (q : ℝ) := hq ▸ div_nonneg ht'.1 hdt.le
    exact_mod_cast this
  have hN : q ≤ N := by
    have : (q : ℝ) ≤ N := hq ▸ (div_le_iff₀ hdt).2 ht'.2
    exact_mod_cast this
  rw [← hqr]
  -- the floor, the ceiling, and the rounded whole count
  rcases hk with rfl | rfl | ⟨hwh, rfl⟩
  · refine ⟨⟨Int.floor_nonneg.2 h0, Int.floor_le_iff.2 (by push_cast; linarith)⟩, ?_⟩
    have h1 : ((⌊q⌋ : ℤ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Int.floor_le q
    have h2 : (q : ℝ) < ((⌊q⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one q
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  · refine ⟨⟨Int.ceil_nonneg h0, Int.ceil_le.2 (by exact_mod_cast hN)⟩, ?_⟩
    have h1 : (q : ℝ) ≤ ((⌈q⌉ : ℤ) : ℝ) := by exact_mod_cast Int.le_ceil q
    have h2 : ((⌈q⌉ : ℤ) : ℝ) < (q : ℝ) + 1 := by exact_mod_cast Int.ceil_lt_add_one q
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  -- a whole count is the quotient
  · have hw' : |((STL.step_stepRound (STL.step_stepCount dt t) : ℤ) : ℚ) - q|
        ≤ ToRat.toRat tol := by
      simpa [STL.step_stepWhole, ← hqdef] using hwh
    have hwr : |((STL.step_stepRound (STL.step_stepCount dt t) : ℤ) : ℝ)
        - toReal (STL.step_stepCount dt t)| ≤ toReal tol := by
      have : (((|((STL.step_stepRound (STL.step_stepCount dt t) : ℤ) : ℚ) - q| : ℚ)) : ℝ)
          ≤ ((ToRat.toRat tol : ℚ) : ℝ) := by exact_mod_cast hw'
      rwa [Rat.cast_abs, Rat.cast_sub, Rat.cast_intCast, hqr, ToRat.toReal_toRat] at this
    have he : ((STL.step_stepRound (STL.step_stepCount dt t) : ℤ) : ℝ)
        = toReal (STL.step_stepCount dt t) := ht.whole _ hwr
    have hr : STL.step_stepRound (STL.step_stepCount dt t) = ⌊q + 1 / 2⌋ := by
      rw [STL.step_stepRound]
      exact if_pos h0
    refine ⟨?_, by rw [he, hqr, sub_self, abs_zero]; exact one_pos⟩
    rw [hr]
    exact ⟨Int.floor_nonneg.2 (by linarith), Int.floor_le_iff.2 (by push_cast; linarith)⟩

omit [ExactLe 𝕋] in
/-- The time of such a number of steps in the unit `dt` is `dt` times that in the unit `1`. -/
private theorem aux_time {N : ℕ} {tol dt t : 𝕋} (hdt : 0 < toReal dt)
    (ht : STL.IsExactStepBound tol dt t) (ht' : (0 ≤ toReal t ∧ toReal t ≤ N * toReal dt))
    (htime : ∀ k : ℤ, 0 ≤ k → k ≤ N → toReal (mulUp
      (if 0 ≤ k then ratUp (k : ℚ) else neg (ratUp ((-k : ℤ) : ℚ))) (one : 𝕋)) = k) (k : ℤ)
    (hk : k = ⌊ToRat.toRat (STL.step_stepCount dt t)⌋ ∨
      k = ⌈ToRat.toRat (STL.step_stepCount dt t)⌉ ∨
      (STL.step_stepWhole tol (STL.step_stepCount dt t) = true ∧
        k = STL.step_stepRound (STL.step_stepCount dt t))) : -- --- CONCL ---
    toReal (STL.step_stepTime (one : 𝕋) k) = k ∧ 0 ≤ k ∧
      toReal (STL.step_stepTime dt k) = k * toReal dt ∧
      Real.toNNReal (toReal (STL.step_stepTime dt k))
        = Real.toNNReal (toReal (STL.step_stepTime (one : 𝕋) k))
          * Real.toNNReal (toReal dt) := by -- --- PROOF ---
  obtain ⟨hr, hn⟩ := aux_counts_in hdt ht ht' k hk
  have h1 : toReal (STL.step_stepTime (one : 𝕋) k) = k := htime k hr.1 hr.2
  have h2 : toReal (STL.step_stepTime dt k) = k * toReal dt := ht.time k hn
  exact ⟨h1, hr.1, h2, by rw [h2, h1, Real.toNNReal_mul (by exact_mod_cast hr.1)]⟩

/-- The window in the unit `dt` is `dt` times the window in the unit `1`, and both are ordered
alike. -/
private theorem aux_window_scale {N : ℕ} {tol dt a b : 𝕋} (hdt : 0 < toReal dt)
    (ha : STL.IsExactStepBound tol dt a) (hb : STL.IsExactStepBound tol dt b)
    (ha' : 0 ≤ toReal a ∧ toReal a ≤ N * toReal dt)
    (hb' : 0 ≤ toReal b ∧ toReal b ≤ N * toReal dt)
    (htime : ∀ k : ℤ, 0 ≤ k → k ≤ N → toReal (mulUp
      (if 0 ≤ k then ratUp (k : ℚ) else neg (ratUp ((-k : ℤ) : ℚ))) (one : 𝕋)) = k)
    (inward : Bool) : -- --- CONCL ---
    let w := STL.step_stepWindow tol dt dt a b inward
    let v := STL.step_stepWindow tol dt one a b inward
    Real.toNNReal (toReal w.1) = Real.toNNReal (toReal v.1) * Real.toNNReal (toReal dt) ∧
    Real.toNNReal (toReal w.2) = Real.toNNReal (toReal v.2) * Real.toNNReal (toReal dt) ∧
    ExactLe.le w.1 w.2 = ExactLe.le v.1 v.2 := by -- --- PROOF ---
  intro w v
  -- the same two whole numbers of steps in both units
  obtain ⟨i, j, hi, hj, hw⟩ : ∃ i j : ℤ,
      (i = ⌊ToRat.toRat (STL.step_stepCount dt a)⌋ ∨
        i = ⌈ToRat.toRat (STL.step_stepCount dt a)⌉ ∨
        (STL.step_stepWhole tol (STL.step_stepCount dt a) = true ∧
          i = STL.step_stepRound (STL.step_stepCount dt a))) ∧
      (j = ⌊ToRat.toRat (STL.step_stepCount dt b)⌋ ∨
        j = ⌈ToRat.toRat (STL.step_stepCount dt b)⌉ ∨
        (STL.step_stepWhole tol (STL.step_stepCount dt b) = true ∧
          j = STL.step_stepRound (STL.step_stepCount dt b))) ∧
      ∀ unit, STL.step_stepWindow tol dt unit a b inward
        = (STL.step_stepTime unit i, STL.step_stepTime unit j) := by
    by_cases hw : (STL.step_stepWhole tol (STL.step_stepCount dt a)
        && STL.step_stepWhole tol (STL.step_stepCount dt b)) = true
    -- whole counts are rounded, else shrunk or grown
    · have hw' := hw
      rw [Bool.and_eq_true] at hw'
      exact ⟨_, _, Or.inr (Or.inr ⟨hw'.1, rfl⟩), Or.inr (Or.inr ⟨hw'.2, rfl⟩),
        fun unit => by simp only [STL.step_stepWindow, hw, if_true]⟩
    · cases inward
      · exact ⟨_, _, Or.inl rfl, Or.inr (Or.inl rfl), fun unit => by
          simp only [STL.step_stepWindow, hw, Bool.false_eq_true, if_false]⟩
      · exact ⟨_, _, Or.inr (Or.inl rfl), Or.inl rfl, fun unit => by
          simp only [STL.step_stepWindow, hw, Bool.false_eq_true, if_false, if_true]⟩
  -- their times in the two units
  obtain ⟨i1, -, i2, i3⟩ := aux_time hdt ha ha' htime i hi
  obtain ⟨j1, -, j2, j3⟩ := aux_time hdt hb hb' htime j hj
  have e1 : w = (STL.step_stepTime dt i, STL.step_stepTime dt j) := hw dt
  have e2 : v = (STL.step_stepTime one i, STL.step_stepTime one j) := hw one
  rw [e1, e2]
  refine ⟨i3, j3, ?_⟩
  rw [Bool.eq_iff_iff, ExactLe.le_iff, ExactLe.le_iff, i1, j1, i2, j2]
  exact mul_le_mul_iff_of_pos_right hdt

/-- The formula on the multiples of `dt` is the formula in steps with every bound times `dt`. -/
private theorem aux_scale_unit {N : ℕ} {tol dt : 𝕋} (hdt : 0 < toReal dt)
    (htime : ∀ k : ℤ, 0 ≤ k → k ≤ N → toReal (mulUp
      (if 0 ≤ k then ratUp (k : ℚ) else neg (ratUp ((-k : ℤ) : ℚ))) (one : 𝕋)) = k)
    (φ : STL.Tree 𝕋 𝕋 n) (hx : φ.HasExactSteps tol dt)
    (hb : φ.HasBoundsIn (N * toReal dt)) : -- --- CONCL ---
    (φ.step_scaleWindows tol dt dt).toReal
      = (φ.step_scaleWindows tol dt one).toReal.map
        (· * Real.toNNReal (toReal dt)) id := by -- --- PROOF ---
  -- node by node: each window is the same count in both units
  induction φ with
  | tt | ff => rfl
  | cmp op e₁ e₂ =>
    simp [STL.Tree.step_scaleWindows, STL.Tree.toReal, STL.Tree.map, aux_expr_map_id]
  | not φ ih =>
    exact congrArg STL.Tree.not (ih hx hb)
  | and φ ψ ih₁ ih₂ =>
    exact congrArg₂ STL.Tree.and (ih₁ hx.1 hb.1) (ih₂ hx.2 hb.2)
  | or φ ψ ih₁ ih₂ =>
    exact congrArg₂ STL.Tree.or (ih₁ hx.1 hb.1) (ih₂ hx.2 hb.2)
  -- next: on a multiple it stays, else both neighbouring steps
  | next a φ ih =>
    have ih := ih hx.2 hb.2
    have key := aux_time hdt hx.1 hb.1 htime
    rw [STL.Tree.step_scaleWindows, STL.Tree.step_scaleWindows]
    split_ifs with hw
    -- a whole count: the same step, else the two around it
    · have h := (key _ (Or.inr (Or.inr ⟨hw, rfl⟩))).2.2.2
      simp only [STL.Tree.toReal, STL.Tree.map] at ih ⊢
      rw [h, ih]
    · have h1 := (key _ (Or.inl rfl)).2.2.2
      have h2 := (key _ (Or.inr (Or.inl rfl))).2.2.2
      simp only [STL.Tree.toReal, STL.Tree.map] at ih ⊢
      rw [h1, h2, ih]
  -- until and finally: an empty shrunk window is `false` in both units
  | «until» a b φ ψ ih₁ ih₂ =>
    obtain ⟨ha, hb', h1, h2⟩ := hx
    have ih₁ := ih₁ h1 hb.2.2.1
    have ih₂ := ih₂ h2 hb.2.2.2
    obtain ⟨e1, e2, e3⟩ := aux_window_scale hdt ha hb' hb.1 hb.2.1 htime true
    rw [STL.Tree.step_scaleWindows, STL.Tree.step_scaleWindows]
    simp only [e3]
    split_ifs
    · simp only [STL.Tree.toReal, STL.Tree.map] at ih₁ ih₂ ⊢
      rw [e1, e2, ih₁, ih₂]
    -- an empty window in both units
    · rfl
  | «finally» a b φ ih =>
    obtain ⟨ha, hb', h1⟩ := hx
    have ih := ih h1 hb.2.2
    obtain ⟨e1, e2, e3⟩ := aux_window_scale hdt ha hb' hb.1 hb.2.1 htime true
    rw [STL.Tree.step_scaleWindows, STL.Tree.step_scaleWindows]
    simp only [e3]
    split_ifs
    · simp only [STL.Tree.toReal, STL.Tree.map] at ih ⊢
      rw [e1, e2, ih]
    · rfl
  -- release and globally: the grown windows
  | release a b φ ψ ih₁ ih₂ =>
    obtain ⟨ha, hb', h1, h2⟩ := hx
    have ih₁ := ih₁ h1 hb.2.2.1
    have ih₂ := ih₂ h2 hb.2.2.2
    obtain ⟨e1, e2, -⟩ := aux_window_scale hdt ha hb' hb.1 hb.2.1 htime false
    rw [STL.Tree.step_scaleWindows, STL.Tree.step_scaleWindows]
    simp only [STL.Tree.toReal, STL.Tree.map] at ih₁ ih₂ ⊢
    rw [e1, e2, ih₁, ih₂]
  | globally a b φ ih =>
    obtain ⟨ha, hb', h1⟩ := hx
    have ih := ih h1 hb.2.2
    obtain ⟨e1, e2, -⟩ := aux_window_scale hdt ha hb' hb.1 hb.2.1 htime false
    rw [STL.Tree.step_scaleWindows, STL.Tree.step_scaleWindows]
    simp only [STL.Tree.toReal, STL.Tree.map] at ih ⊢
    rw [e1, e2, ih]


/-! The negation normal form keeps the hypotheses. -/

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- The negation normal form keeps the bounds. -/
private theorem aux_nnf_bounds (T : ℝ) (φ : STL.Tree 𝕋 𝕋 n) (neg : Bool)
    (h : φ.HasBoundsIn T) : -- --- CONCL ---
    (φ.nnfWith STL.Cmp.negate neg).HasBoundsIn T := by -- --- PROOF ---
  induction φ generalizing neg with
  | tt | ff | cmp => cases neg <;> trivial
  | not φ ih => cases neg <;> exact ih _ h
  | and φ ψ ih₁ ih₂ => cases neg <;> exact ⟨ih₁ _ h.1, ih₂ _ h.2⟩
  | or φ ψ ih₁ ih₂ => cases neg <;> exact ⟨ih₁ _ h.1, ih₂ _ h.2⟩
  | «until» a b φ ψ ih₁ ih₂ => cases neg <;> exact ⟨h.1, h.2.1, ih₁ _ h.2.2.1, ih₂ _ h.2.2.2⟩
  | release a b φ ψ ih₁ ih₂ => cases neg <;> exact ⟨h.1, h.2.1, ih₁ _ h.2.2.1, ih₂ _ h.2.2.2⟩
  | «finally» a b φ ih => cases neg <;> exact ⟨h.1, h.2.1, ih _ h.2.2⟩
  | globally a b φ ih => cases neg <;> exact ⟨h.1, h.2.1, ih _ h.2.2⟩
  | next a φ ih => cases neg <;> exact ⟨h.1, ih _ h.2⟩

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- The negation normal form keeps the exact steps. -/
private theorem aux_nnf_steps (tol dt : 𝕋) (φ : STL.Tree 𝕋 𝕋 n) (neg : Bool)
    (h : φ.HasExactSteps tol dt) : -- --- CONCL ---
    (φ.nnfWith STL.Cmp.negate neg).HasExactSteps tol dt := by -- --- PROOF ---
  induction φ generalizing neg with
  | tt | ff | cmp => cases neg <;> trivial
  | not φ ih => cases neg <;> exact ih _ h
  | and φ ψ ih₁ ih₂ => cases neg <;> exact ⟨ih₁ _ h.1, ih₂ _ h.2⟩
  | or φ ψ ih₁ ih₂ => cases neg <;> exact ⟨ih₁ _ h.1, ih₂ _ h.2⟩
  | «until» a b φ ψ ih₁ ih₂ => cases neg <;> exact ⟨h.1, h.2.1, ih₁ _ h.2.2.1, ih₂ _ h.2.2.2⟩
  | release a b φ ψ ih₁ ih₂ => cases neg <;> exact ⟨h.1, h.2.1, ih₁ _ h.2.2.1, ih₂ _ h.2.2.2⟩
  | «finally» a b φ ih => cases neg <;> exact ⟨h.1, h.2.1, ih _ h.2.2⟩
  | globally a b φ ih => cases neg <;> exact ⟨h.1, h.2.1, ih _ h.2.2⟩
  | next a φ ih => cases neg <;> exact ⟨h.1, ih _ h.2⟩


-- =======================================  MAIN THEOREM  ======================================= --

/-- A trace in steps that satisfies the formula in steps satisfies the formula. -/
theorem STL.Tree.sat_of_sat_scaleTimeFloat_one (tol dt : 𝕋) (nnf : Bool) (N : ℕ)
    (φ : STL.Tree 𝕋 𝕋 n) (ξ : ℝ≥0 → Fin n → ℝ) (hdt : 0 < SoundFloatArithmetic.toReal dt)
    (hx : φ.HasExactSteps tol dt) (hb : φ.HasBoundsIn (N * SoundFloatArithmetic.toReal dt))
    (htime : ∀ k : ℤ, 0 ≤ k → k ≤ N → SoundFloatArithmetic.toReal (mulUp
      (if 0 ≤ k then ratUp (k : ℚ) else neg (ratUp ((-k : ℤ) : ℚ))) (one : 𝕋)) = k)
    (h : (STL.Tree.scaleTimeFloat tol dt one
      (if nnf then φ.negationNormalForm else φ)).toReal.Satisfies
        (fun s => ξ (s * Real.toNNReal (SoundFloatArithmetic.toReal dt)))) : -- --- CONCL ---
    φ.toReal.Satisfies ξ := by -- --- PROOF ---
  set φ' := if nnf then φ.negationNormalForm else φ with hφ'
  -- the negation normal form means the same and keeps the hypotheses
  have hx' : φ'.HasExactSteps tol dt := by
    rw [hφ']
    split_ifs
    exacts [aux_nnf_steps tol dt φ false hx, hx]
  have hb' : φ'.HasBoundsIn (N * SoundFloatArithmetic.toReal dt) := by
    rw [hφ']
    split_ifs
    exacts [aux_nnf_bounds _ φ false hb, hb]
  suffices H : φ'.toReal.Satisfies ξ by
    rw [hφ'] at H
    split_ifs at H
    · rwa [STL.Tree.negationNormalForm_toReal, STL.Tree.sat_negationNormalForm] at H
    · exact H
  refine STL.Tree.sat_of_sat_scaleTimeFloat tol dt φ' ξ hdt hx' ?_
  -- the windows on the multiples of `dt` are those in steps, times `dt`
  have hc : 0 < Real.toNNReal (SoundFloatArithmetic.toReal dt) := Real.toNNReal_pos.2 hdt
  have he : (φ'.scaleTimeFloat tol dt dt).toReal = (φ'.scaleTimeFloat tol dt one).toReal.map
      (· * Real.toNNReal (SoundFloatArithmetic.toReal dt)) id := by
    unfold STL.Tree.scaleTimeFloat
    split_ifs
    · exact aux_scale_unit hdt htime _ (aux_nnf_steps tol dt φ' false hx')
        (aux_nnf_bounds _ φ' false hb')
    · exact aux_scale_unit hdt htime _ hx' hb'
  rw [he, aux_sat_mapTime hc]
  exact h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
