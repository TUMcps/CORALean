module

public import CORALean.Specification.STL.Definitions.HasExactSteps
public import CORALean.Specification.STL.Operations.TreeScaleTimeFloat
public import CORALean.Specification.STL.Operations.TreeToReal
public import CORALean.Specification.STL.Theorems.Basic
public import CORALean.Specification.STL.Theorems.TreeNegationNormalFormToReal

@[expose] public section

/-!
# A trace that satisfies the formula on whole time steps satisfies the formula

`consistentTimeStep` moves every window of a formula to multiples of `dt`. Where the step counting
is exact, a trace that satisfies the result satisfies the formula, so that a check of the result on
the sets of a reachable set of step `dt` is a check of the formula.

## Inputs
* `tol` – the tolerance of a whole number of steps
* `dt` – time step
* `φ` – formula
* `ξ` – trace

## Hypotheses
* `hdt` – the time step is positive
* `hx` – the step counting of every bound is exact
* `h` – the trace satisfies the formula on whole steps

## Conclusion
* the trace satisfies the formula
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic
open scoped NNReal

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] [ExactLe 𝕋] in
/-- A smaller window with stronger operands makes a stronger until. -/
private theorem aux_until_mono {a b a' b' : ℝ≥0} {P Q P' Q' : (ℝ≥0 → Fin n → ℝ) → Prop}
    {ξ : ℝ≥0 → Fin n → ℝ} (ha : a ≤ a') (hb : b' ≤ b) (hP : ∀ ζ, P' ζ → P ζ)
    (hQ : ∀ ζ, Q' ζ → Q ζ) (h : STL.Tree.HasUntilWitness a' b' P' Q' ξ) :
    STL.Tree.HasUntilWitness a b P Q ξ := by
  obtain ⟨t, h1, h2, h3, h4⟩ := h
  exact ⟨t, ha.trans h1, h2.trans hb, hQ _ h3, fun t' ht' => hP _ (h4 t' ht')⟩

/-- A formula without temporal operators keeps its form. -/
private theorem aux_scale_atemporal (tol dt unit : 𝕋) (φ : STL.Tree 𝕋 𝕋 n)
    (h : φ.temporal = false) : -- --- CONCL ---
    φ.step_scaleWindows tol dt unit = φ := by -- --- PROOF ---
  induction φ with
  | tt | ff | cmp => rfl
  | not φ ih => rw [STL.Tree.step_scaleWindows, ih h]
  | and φ ψ ih₁ ih₂ =>
    simp only [STL.Tree.temporal, Bool.or_eq_false_iff] at h
    rw [STL.Tree.step_scaleWindows, ih₁ h.1, ih₂ h.2]
  | or φ ψ ih₁ ih₂ =>
    simp only [STL.Tree.temporal, Bool.or_eq_false_iff] at h
    rw [STL.Tree.step_scaleWindows, ih₁ h.1, ih₂ h.2]
  | «until» | release | «finally» | globally | next => simp [STL.Tree.temporal] at h

omit [ExactLe 𝕋] in
/-- The counts that the window uses are next to the quotient, and written back exactly. -/
private theorem aux_counts (tol dt t : 𝕋) (hdt : 0 < toReal dt)
    (h : STL.IsExactStepBound tol dt t) : -- --- CONCL ---
    let f := STL.step_stepCount dt t
    toReal (STL.step_stepTime dt ⌈ToRat.toRat f⌉) = ⌈ToRat.toRat f⌉ * toReal dt ∧
    toReal (STL.step_stepTime dt ⌊ToRat.toRat f⌋) = ⌊ToRat.toRat f⌋ * toReal dt ∧
    (STL.step_stepWhole tol f = true →
      toReal (STL.step_stepTime dt (STL.step_stepRound f)) = toReal t) ∧
    (toReal t / toReal dt ≤ ⌈ToRat.toRat f⌉) ∧ (⌊ToRat.toRat f⌋ ≤ toReal t
      / toReal dt) := by -- --- PROOF ---
  intro f
  have hf : ((ToRat.toRat f : ℚ) : ℝ) = toReal t / toReal dt :=
    (ToRat.toReal_toRat f).trans h.count
  have htime : ∀ k : ℤ, |(k : ℚ) - ToRat.toRat f| < 1 →
      toReal (STL.step_stepTime dt k) = k * toReal dt := by
    intro k hk
    refine h.time k ?_
    have : (((|(k : ℚ) - ToRat.toRat f| : ℚ)) : ℝ) < 1 := by exact_mod_cast hk
    rwa [Rat.cast_abs, Rat.cast_sub, Rat.cast_intCast, ToRat.toReal_toRat] at this
  -- the ceiling and the floor lie less than 1 from the quotient
  have hceil : |((⌈ToRat.toRat f⌉ : ℤ) : ℚ) - ToRat.toRat f| < 1 := by
    rw [abs_lt]
    exact ⟨by linarith [Int.le_ceil (ToRat.toRat f)],
      by linarith [Int.ceil_lt_add_one (ToRat.toRat f)]⟩
  have hfloor : |((⌊ToRat.toRat f⌋ : ℤ) : ℚ) - ToRat.toRat f| < 1 := by
    rw [abs_lt]
    exact ⟨by linarith [Int.lt_floor_add_one (ToRat.toRat f)],
      by linarith [Int.floor_le (ToRat.toRat f)]⟩
  -- a whole count is the rounded one, and it is the quotient
  refine ⟨htime _ hceil, htime _ hfloor, fun hw => ?_, ?_, ?_⟩
  · have hw' : |((STL.step_stepRound f : ℤ) : ℚ) - ToRat.toRat f| ≤ ToRat.toRat tol := by
      simpa [STL.step_stepWhole] using hw
    -- the same over the reals
    have hwr : |((STL.step_stepRound f : ℤ) : ℝ) - toReal f| ≤ toReal tol := by
      have : (((|((STL.step_stepRound f : ℤ) : ℚ) - ToRat.toRat f| : ℚ)) : ℝ)
          ≤ ((ToRat.toRat tol : ℚ) : ℝ) := by exact_mod_cast hw'
      rwa [Rat.cast_abs, Rat.cast_sub, Rat.cast_intCast, ToRat.toReal_toRat,
        ToRat.toReal_toRat] at this
    have he : ((STL.step_stepRound f : ℤ) : ℝ) = toReal f := h.whole _ hwr
    -- the rounded count is the value itself
    have he' : ((STL.step_stepRound f : ℤ) : ℚ) = ToRat.toRat f := by
      have : (((STL.step_stepRound f : ℤ) : ℚ) : ℝ) = ((ToRat.toRat f : ℚ) : ℝ) := by
        rw [Rat.cast_intCast, ToRat.toReal_toRat]
        exact he
      exact_mod_cast this
    rw [htime _ (by rw [he', sub_self, abs_zero]; exact one_pos), he]
    have hc : toReal f = toReal t / toReal dt := h.count
    rw [hc, div_mul_cancel₀ _ hdt.ne']
  -- the ceiling above and the floor below the quotient
  · rw [← hf]
    have := Int.le_ceil (ToRat.toRat f)
    exact_mod_cast this
  · rw [← hf]
    have := Int.floor_le (ToRat.toRat f)
    exact_mod_cast this

omit [ExactLe 𝕋] in
/-- The window of a bound pair lies inside (`inward`) or around the given one. -/
private theorem aux_window (tol dt a b : 𝕋) (hdt : 0 < toReal dt)
    (ha : STL.IsExactStepBound tol dt a) (hb : STL.IsExactStepBound tol dt b)
    (inward : Bool) : -- --- CONCL ---
    let w := STL.step_stepWindow tol dt dt a b inward
    (inward = true → toReal a ≤ toReal w.1 ∧ toReal w.2 ≤ toReal b) ∧
    (inward = false → toReal w.1 ≤ toReal a ∧ toReal b ≤ toReal w.2) := by -- --- PROOF ---
  intro w
  obtain ⟨hac, haf, haw, hal, hau⟩ := aux_counts tol dt a hdt ha
  obtain ⟨hbc, hbf, hbw, hbl, hbu⟩ := aux_counts tol dt b hdt hb
  rw [div_le_iff₀ hdt] at hal hbl
  rw [le_div_iff₀ hdt] at hau hbu
  -- both bounds whole, or shrunk or grown
  by_cases hw : (STL.step_stepWhole tol (STL.step_stepCount dt a)
      && STL.step_stepWhole tol (STL.step_stepCount dt b)) = true
  · simp only [w, STL.step_stepWindow, hw, if_true]
    rw [Bool.and_eq_true] at hw
    rw [haw hw.1, hbw hw.2]
    exact ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨le_rfl, le_rfl⟩⟩
  · simp only [w, STL.step_stepWindow, hw, Bool.false_eq_true, if_false]
    cases inward with
    | true =>
      simp only [if_true, hac, hbf, Bool.true_eq_false, false_implies, and_true, true_implies]
      exact ⟨hal, hbu⟩
    | false =>
      simp only [Bool.false_eq_true, if_false, haf, hbc, false_implies, true_and, true_implies]
      exact ⟨hau, hbl⟩

/-- On a formula without negated temporal operators, the moved windows make the formula stronger. -/
private theorem aux_sat_scale (tol dt : 𝕋) (hdt : 0 < toReal dt) (φ : STL.Tree 𝕋 𝕋 n)
    (hn : φ.step_negatesTemporal = false) (hx : φ.HasExactSteps tol dt) (ξ : ℝ≥0 → Fin n → ℝ)
    (h : (φ.step_scaleWindows tol dt dt).toReal.Satisfies ξ) : -- --- CONCL ---
    φ.toReal.Satisfies ξ := by -- --- PROOF ---
  induction φ generalizing ξ with
  | tt | ff | cmp => exact h
  | not φ _ =>
    simp only [STL.Tree.step_negatesTemporal, Bool.or_eq_false_iff] at hn
    rwa [STL.Tree.step_scaleWindows, aux_scale_atemporal tol dt dt φ hn.1] at h
  | and φ ψ ih₁ ih₂ =>
    simp only [STL.Tree.step_negatesTemporal, Bool.or_eq_false_iff] at hn
    exact ⟨ih₁ hn.1 hx.1 ξ h.1, ih₂ hn.2 hx.2 ξ h.2⟩
  | or φ ψ ih₁ ih₂ =>
    simp only [STL.Tree.step_negatesTemporal, Bool.or_eq_false_iff] at hn
    exact h.imp (ih₁ hn.1 hx.1 ξ) (ih₂ hn.2 hx.2 ξ)
  -- next keeps its step, or becomes a globally over the two steps next to it
  | next a φ ih =>
    simp only [STL.Tree.step_negatesTemporal] at hn
    obtain ⟨-, -, hw, hal, hau⟩ := aux_counts tol dt a hdt hx.1
    change φ.toReal.Satisfies (Time.shift ξ (Real.toNNReal (toReal a)))
    refine ih hn hx.2 _ ?_
    rw [STL.Tree.step_scaleWindows] at h
    split_ifs at h with hc
    · rw [← hw hc]
      exact h
    · obtain ⟨hac, haf, -⟩ := aux_counts tol dt a hdt hx.1
      rw [div_le_iff₀ hdt] at hal
      rw [le_div_iff₀ hdt] at hau
      by_contra hno
      refine h ⟨Real.toNNReal (toReal a), Real.toNNReal_mono (haf ▸ hau),
        Real.toNNReal_mono (hac ▸ hal), hno, fun _ _ => trivial⟩
  -- until and finally: a smaller window with stronger operands
  | «until» a b φ ψ ih₁ ih₂ =>
    simp only [STL.Tree.step_negatesTemporal, Bool.or_eq_false_iff] at hn
    obtain ⟨ha, hb, h1, h2⟩ := hx
    rw [STL.Tree.step_scaleWindows] at h
    split_ifs at h
    · have hw := (aux_window tol dt a b hdt ha hb true).1 rfl
      exact aux_until_mono (Real.toNNReal_mono hw.1) (Real.toNNReal_mono hw.2)
        (ih₁ hn.1 h1) (ih₂ hn.2 h2) h
    · exact h.elim
  | «finally» a b φ ih =>
    simp only [STL.Tree.step_negatesTemporal] at hn
    obtain ⟨ha, hb, h1⟩ := hx
    rw [STL.Tree.step_scaleWindows] at h
    split_ifs at h
    · have hw := (aux_window tol dt a b hdt ha hb true).1 rfl
      exact aux_until_mono (Real.toNNReal_mono hw.1) (Real.toNNReal_mono hw.2)
        (fun _ => id) (ih hn h1) h
    · exact h.elim
  -- release and globally: the duals, over a larger window
  | release a b φ ψ ih₁ ih₂ =>
    simp only [STL.Tree.step_negatesTemporal, Bool.or_eq_false_iff] at hn
    obtain ⟨ha, hb, h1, h2⟩ := hx
    have hw := (aux_window tol dt a b hdt ha hb false).2 rfl
    exact fun hu => h (aux_until_mono (Real.toNNReal_mono hw.1) (Real.toNNReal_mono hw.2)
      (fun ζ hz hs => hz (ih₁ hn.1 h1 ζ hs)) (fun ζ hz hs => hz (ih₂ hn.2 h2 ζ hs)) hu)
  | globally a b φ ih =>
    simp only [STL.Tree.step_negatesTemporal] at hn
    obtain ⟨ha, hb, h1⟩ := hx
    have hw := (aux_window tol dt a b hdt ha hb false).2 rfl
    exact fun hu => h (aux_until_mono (Real.toNNReal_mono hw.1) (Real.toNNReal_mono hw.2)
      (fun _ => id) (fun ζ hz hs => hz (ih hn h1 ζ hs)) hu)

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋] [ToRat 𝕋] in
/-- The negation normal form has no negated temporal operator. -/
private theorem aux_nnf_negates (φ : STL.Tree 𝕋 𝕋 n) (neg : Bool) : -- --- CONCL ---
    (φ.nnfWith STL.Cmp.negate neg).step_negatesTemporal = false := by -- --- PROOF ---
  induction φ generalizing neg with
  | tt | ff | cmp => cases neg <;> rfl
  | not φ ih => cases neg <;> simp [STL.Tree.nnfWith, ih]
  | and φ ψ ih₁ ih₂ =>
    cases neg <;> simp [STL.Tree.nnfWith, STL.Tree.step_negatesTemporal, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    cases neg <;> simp [STL.Tree.nnfWith, STL.Tree.step_negatesTemporal, ih₁, ih₂]
  | «until» a b φ ψ ih₁ ih₂ =>
    cases neg <;> simp [STL.Tree.nnfWith, STL.Tree.step_negatesTemporal, ih₁, ih₂]
  | release a b φ ψ ih₁ ih₂ =>
    cases neg <;> simp [STL.Tree.nnfWith, STL.Tree.step_negatesTemporal, ih₁, ih₂]
  | «finally» a b φ ih => cases neg <;> simp [STL.Tree.nnfWith, STL.Tree.step_negatesTemporal, ih]
  | globally a b φ ih => cases neg <;> simp [STL.Tree.nnfWith, STL.Tree.step_negatesTemporal, ih]
  | next a φ ih => cases neg <;> simp [STL.Tree.nnfWith, STL.Tree.step_negatesTemporal, ih]

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- The negation normal form keeps the bounds. -/
private theorem aux_nnf_exact (tol dt : 𝕋) (φ : STL.Tree 𝕋 𝕋 n) (neg : Bool)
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

/-- A trace that satisfies the formula on whole time steps satisfies the formula. -/
theorem STL.Tree.sat_of_sat_scaleTimeFloat (tol dt : 𝕋) (φ : STL.Tree 𝕋 𝕋 n)
    (ξ : ℝ≥0 → Fin n → ℝ) (hdt : 0 < SoundFloatArithmetic.toReal dt) (hx : φ.HasExactSteps tol dt)
    (h : (φ.scaleTimeFloat tol dt dt).toReal.Satisfies ξ) : -- --- CONCL ---
    φ.toReal.Satisfies ξ := by -- --- PROOF ---
  unfold STL.Tree.scaleTimeFloat at h
  split_ifs at h with hn
  -- the negation normal form means the same
  · have hs := aux_sat_scale tol dt hdt _ (aux_nnf_negates φ false)
      (aux_nnf_exact tol dt φ false hx) ξ h
    change φ.negationNormalForm.toReal.Satisfies ξ at hs
    rwa [STL.Tree.negationNormalForm_toReal, STL.Tree.sat_negationNormalForm] at hs
  · exact aux_sat_scale tol dt hdt φ (Bool.not_eq_true _ ▸ hn) hx ξ h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
