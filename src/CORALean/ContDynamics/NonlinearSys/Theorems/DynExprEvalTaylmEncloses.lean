module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprEvalTaylm
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEncloseFloatMemOfIsInDomain
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularCheckSound
public import CORALean.ContSet.Taylm.Float.Theorems.BoundsMonoMem
public import CORALean.ContSet.Taylm.Float.Theorems.ConstSparseOuter
public import CORALean.ContSet.Taylm.Float.Theorems.FromRangeOuter
public import CORALean.ContSet.Taylm.Float.Theorems.MinusMergedOuter
public import CORALean.ContSet.Taylm.Float.Theorems.PlusMergedOuter
public import CORALean.ContSet.Taylm.Float.Theorems.PowBinaryOuter
public import CORALean.ContSet.Taylm.Float.Theorems.ScaleOuter
public import CORALean.ContSet.Taylm.Float.Theorems.TimesMergedOuter
public import CORALean.ContSet.Taylm.Float.Theorems.UminusOuter

@[expose] public section

/-!
# The model of a dynamics tree encloses the tree's value

By induction over the tree: every operation of the models encloses the operation of the values,
and an operation on ranges is enclosed by its natural extension (`encloseFloat_mem_of_isInDomain`)
within the domain that the evaluation checks itself. The statement is for a run that returns a
model, of the tree read with its float constants as reals.

## Inputs
* `p` – tuning of the elementary functions
* `N` – expansion order of the constants
* `F` – models of the variables
* `f` – functions of the variables

## Hypotheses
* `hF` – each model encloses its function

## Conclusion
* any returned model encloses the tree's value at the functions
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A returned range holds the operation at every point of the operands' ranges. -/
private theorem aux_opRange {p : ℕ} {op : DynExpr 𝕋} {A B I : Interval 𝕋}
    (h : DynExpr.step_opRange p op A B = some I) {a b : ℝ}
    (ha : toReal A.inf ≤ a ∧ a ≤ toReal A.sup)
    (hb : toReal B.inf ≤ b ∧ b ≤ toReal B.sup) : -- --- CONCL ---
    toReal I.inf ≤ op.eval ![a, b] (Fin.elim0 : Vec ℝ 0)
      ∧ op.eval ![a, b] (Fin.elim0 : Vec ℝ 0) ≤ toReal I.sup := by -- --- PROOF ---
  simp only [DynExpr.step_opRange] at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    refine DynExpr.encloseFloat_mem_of_isInDomain (DynExpr.isRegularCheck_sound hc).1
      (x := ![a, b]) (u := Fin.elim0) (fun i => ?_) (fun i => i.elim0) 0
    fin_cases i
    · exact ha
    · exact hb
  · cases h

/-- The model of an operation on ranges encloses the operation of the functions. -/
private theorem aux_ranged {p : ℕ} {op : DynExpr 𝕋} {A B T : Taylm 𝕋 n} {f g : Vec ℝ n → ℝ}
    (hA : A.Encloses f) (hB : B.Encloses g) (h : DynExpr.step_ranged p op A B = some T) :
    T.Encloses fun t => op.eval ![f t, g t] (Fin.elim0 : Vec ℝ 0) := by
  obtain ⟨I, hI, rfl⟩ := Option.map_eq_some_iff.mp h
  intro t ht
  have hr := aux_opRange hI (Taylm.boundsMono_mem hA ht) (Taylm.boundsMono_mem hB ht)
  exact Taylm.fromRange_outer n _ _ _ hr.1 hr.2 t ht

omit [ToRat 𝕋] in
/-- The product with a number of the range `Q`, given only as such. -/
private theorem aux_timesInverse {A : Taylm 𝕋 n} {f y : Vec ℝ n → ℝ} {Q : Interval 𝕋}
    (hA : A.Encloses f)
    (hy : ∀ t ∈ Real.Taylm.box n, toReal Q.inf ≤ y t ∧ y t ≤ toReal Q.sup) : -- --- CONCL ---
    (DynExpr.step_timesInverse A Q).Encloses fun t => f t * y t := by -- --- PROOF ---
  intro t ht
  have hs := Taylm.scale_outer hA Q.sup t ht
  obtain ⟨hy1, hy2⟩ := hy t ht
  obtain ⟨hf1, hf2⟩ := Taylm.boundsMono_mem hA ht
  -- the error of the upper end: at most the size of `f` times the width of `Q`
  set M := maximum A.boundsMono.sup (FloatOps.neg A.boundsMono.inf)
  set e := mulUp M (subUp Q.sup Q.inf)
  have hM : |f t| ≤ toReal M := by
    rw [toReal_maximum, toReal_neg]
    have := le_max_right (toReal A.boundsMono.sup) (-toReal A.boundsMono.inf)
    exact abs_le.2 ⟨by linarith, hf2.trans (le_max_left _ _)⟩
  have hw : |y t - toReal Q.sup| ≤ toReal (subUp Q.sup Q.inf) := by
    have := sub_le_subUp Q.sup Q.inf
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have he : |f t * (y t - toReal Q.sup)| ≤ toReal e := by
    rw [abs_mul]
    exact (mul_le_mul hM hw (abs_nonneg _) ((abs_nonneg _).trans hM)).trans (mul_le_mulUp _ _)
  obtain ⟨he1, he2⟩ := abs_le.1 he
  -- the error box takes it
  have h1 := addDown_le_add (A.scale Q.sup).I_error.inf (FloatOps.neg e)
  have h2 := add_le_addUp (A.scale Q.sup).I_error.sup e
  rw [toReal_neg] at h1
  have hd : f t * y t = f t * toReal Q.sup + f t * (y t - toReal Q.sup) := by ring
  simp only [Taylm.inflated, Real.Taylm.poly, DynExpr.step_timesInverse] at hs ⊢
  constructor <;> linarith [hs.1, hs.2]

/-- The quotient of two models. -/
private theorem aux_quotient {p : ℕ} {A B T : Taylm 𝕋 n} {f g : Vec ℝ n → ℝ}
    (hA : A.Encloses f) (hB : B.Encloses g)
    (h : DynExpr.step_quotient p A B = some T) : -- --- CONCL ---
    T.Encloses fun t => f t / g t := by -- --- PROOF ---
  obtain ⟨Q, hQ, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [div_eq_mul_inv]
    refine aux_timesInverse hA fun t ht => ?_
    have := aux_opRange hQ (Taylm.boundsMono_mem hA ht) (Taylm.boundsMono_mem hB ht)
    simpa [DynExpr.eval] using this
  · simpa [DynExpr.eval] using aux_ranged hA hB h


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.evalTaylm_encloses (p N : ℕ) {F : Fin m → Taylm 𝕋 n}
    {f : Fin m → Vec ℝ n → ℝ} (hF : ∀ i, (F i).Encloses (f i)) : -- --- CONCL ---
    ∀ (e : DynExpr 𝕋) {T : Taylm 𝕋 n}, e.evalTaylm p N F = some T →
      T.Encloses fun t => e.eval (fun i => f i t) (Fin.elim0 : Vec ℝ 0) := by -- --- PROOF ---
  -- a function of one operand, on its range
  have fn : ∀ {a op : DynExpr 𝕋} {T : Taylm 𝕋 n} {g : Vec ℝ n → ℝ},
      (∀ {A}, a.evalTaylm p N F = some A → A.Encloses g) →
      ((a.evalTaylm p N F).bind fun A => step_ranged p op A A) = some T →
      T.Encloses fun t => op.eval ![g t, g t] (Fin.elim0 : Vec ℝ 0) := fun ha h => by
    obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
    exact aux_ranged (ha hA) (ha hA) h
  intro e
  induction e with
  -- 1. the leaves
  | zero =>
    intro T h
    simp only [evalTaylm, Option.some.injEq] at h
    have := (Taylm.constSparse_outer n (FloatOps.zero : 𝕋) N).1
    rw [toReal_zero] at this
    exact h ▸ this
  | one =>
    intro T h
    simp only [evalTaylm, Option.some.injEq] at h
    have := (Taylm.constSparse_outer n (FloatOps.one : 𝕋) N).1
    rw [toReal_one] at this
    exact h ▸ this
  -- a constant with its rounding paid in the model
  | const c =>
    intro T h
    simp only [evalTaylm, Option.some.injEq] at h
    exact h ▸ (Taylm.constSparse_outer n c N).1
  | x i =>
    intro T h
    simp only [evalTaylm] at h
    split at h
    · rename_i hi
      simp only [Option.some.injEq] at h
      simpa only [DynExpr.eval, dif_pos hi] using h ▸ hF ⟨i, hi⟩
    · cases h
  -- an input has no model
  | u j => intro T h; cases h
  -- 2. the operations of the models
  | add a b iha ihb =>
    intro T h
    simp only [evalTaylm, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A, hA, B, hB, rfl⟩ := h
    exact Taylm.plusMerged_outer (iha hA) (ihb hB)
  | sub a b iha ihb =>
    intro T h
    simp only [evalTaylm, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A, hA, B, hB, rfl⟩ := h
    exact Taylm.minusMerged_outer (iha hA) (ihb hB)
  | mul a b iha ihb =>
    intro T h
    simp only [evalTaylm, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A, hA, B, hB, rfl⟩ := h
    exact Taylm.timesMerged_outer _ (iha hA) (ihb hB)
  -- the negation, then the quotient and the powers
  | neg a iha =>
    intro T h
    simp only [evalTaylm, Option.map_eq_some_iff] at h
    obtain ⟨A, hA, rfl⟩ := h
    exact Taylm.uminus_outer (iha hA)
  | div a b iha ihb =>
    intro T h
    simp only [evalTaylm, Option.bind_eq_some_iff] at h
    obtain ⟨A, hA, B, hB, h⟩ := h
    exact aux_quotient (iha hA) (ihb hB) h
  | pow a k iha =>
    intro T h
    simp only [evalTaylm, Option.bind_eq_some_iff] at h
    obtain ⟨A, hA, h⟩ := h
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      simpa only [DynExpr.eval, if_pos hk] using h ▸ Taylm.powBinary_outer (iha hA) k.toNat
    · simpa [DynExpr.eval] using aux_ranged (iha hA) (iha hA) h
  -- 3. the functions on the range of their operand
  | sin a iha => intro T h; simpa [DynExpr.eval] using fn iha h
  | cos a iha => intro T h; simpa [DynExpr.eval] using fn iha h
  | exp a iha => intro T h; simpa [DynExpr.eval] using fn iha h
  | sqrt a iha => intro T h; simpa [DynExpr.eval] using fn iha h
  | log a iha => intro T h; simpa [DynExpr.eval] using fn iha h
  | tan a iha => intro T h; simpa [DynExpr.eval] using fn iha h
  | atan a iha => intro T h; simpa [DynExpr.eval] using fn iha h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
