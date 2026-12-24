module

public import CORALean.HybridDynamics.Operations.LevelSetTightenDomain
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularCheckSound
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEncloseFloatMemOfIsInDomain
public import CORALean.Specification.SyntaxTree.Theorems.Basic
public import CORALean.Specification.SyntaxTree.Theorems.FunHanPlusFloatSound
public import CORALean.Specification.SyntaxTree.Theorems.FunHanMinusFloatSound
public import CORALean.Specification.SyntaxTree.Theorems.FunHanTimesFloatSound
public import CORALean.Specification.SyntaxTree.Theorems.FunHanPowerFloatSound
public import CORALean.Specification.SyntaxTree.Theorems.FunHanSqrtFloatSound
public import CORALean.Specification.SyntaxTree.Theorems.FunHanExpFloatSound
public import CORALean.Specification.SyntaxTree.Theorems.FunHanLogFloatSound
public import CORALean.Specification.SyntaxTree.Theorems.FunHanSinFloatSound
public import CORALean.Specification.SyntaxTree.Theorems.FunHanCosFloatSound
public import CORALean.Specification.SyntaxTree.Theorems.FunHanTanFloatSound
public import CORALean.Specification.SyntaxTree.Theorems.FunHanAtanFloatSound
public import CORALean.Specification.SyntaxTree.Theorems.PiFloatContains

@[expose] public section

/-!
# `LevelSet.tightenDomainFloat` keeps every point of the level set in the box

By induction on the tree: a point of the cut box at which the node takes a value of the target has
each operand's value in the range its `funHan` returns, so it stays in every narrowed side. Hence
every point of the box at which all constraints vanish lies in the box returned, and in particular
`none` is returned only where there is no such point.

## Inputs
* `p` – tuning of the elementary functions
* `k` – Newton steps of `pi`
* `steps` – Newton steps of the roots
* `fs` – constraint trees
* `box` – box of the states
* `x` – point

## Hypotheses
* `hx` – the point lies in the box
* `hf` – every constraint vanishes at the point

## Conclusion
* a box is returned and it holds the point
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The tree passes the domain check on the box. -/
private abbrev LevelSet.aux_reg (p : ℕ) (B : Interval (Vec 𝕋 n)) (e : DynExpr 𝕋) : Prop :=
  e.isRegularCheck p B (Interval.point Fin.elim0 : Interval (Vec 𝕋 0)) = true

/-- The range of a regular tree holds its value at a point of the box. -/
private theorem LevelSet.aux_range_contains {p : ℕ} {B : Interval (Vec 𝕋 n)} {e : DynExpr 𝕋}
    (he : LevelSet.aux_reg p B e)
    {x : Vec ℝ n} (hx : x ∈ B.toSet) : -- --- CONCL ---
    SyntaxTree.Dom.contains (LevelSet.step_range p B e)
      (e.eval x (Fin.elim0 : Vec ℝ 0)) := by -- --- PROOF ---
  have hu : (Fin.elim0 : Vec ℝ 0) ∈ (Interval.point Fin.elim0 : Interval (Vec 𝕋 0)).toSet :=
    fun i => i.elim0
  exact DynExpr.encloseFloat_mem_of_isInDomain (DynExpr.isRegularCheck_sound he).1 hx hu 0

omit [ToRat 𝕋] in
/-- A value of the target and of the range is in their meet, which then is not certified empty. -/
private theorem LevelSet.aux_meet {I J : Interval (Vec 𝕋 1)} {y : ℝ}
    (hI : SyntaxTree.Dom.contains I y) (hJ : SyntaxTree.Dom.contains J y) : -- --- CONCL ---
    SyntaxTree.Dom.contains (Interval.intersection I J) y
      ∧ Float.SyntaxTree.Dom.IsWithin (Interval.intersection I J) J
      ∧ ¬ ltStrict ((Interval.intersection I J).sup 0)
        ((Interval.intersection I J).inf 0) = true := by -- --- PROOF ---
  have h : SyntaxTree.Dom.contains (Interval.intersection I J) y := by
    simp only [Float.SyntaxTree.Dom.contains, Interval.intersection, toReal_maximum,
      toReal_minimum]
    exact ⟨max_le hI.1 hJ.1, le_min hI.2 hJ.2⟩
  refine ⟨h, ?_, fun hc => ?_⟩
  · simp only [Float.SyntaxTree.Dom.IsWithin, Interval.intersection, toReal_maximum,
      toReal_minimum]
    exact ⟨le_max_right _ _, min_le_right _ _⟩
  · exact absurd (h.1.trans h.2) (not_le.mpr (toReal_lt_of_ltStrict hc))

/-- One constraint node: the narrowed box holds the point. -/
private theorem LevelSet.aux_backward {p k steps : ℕ} {B : Interval (Vec 𝕋 n)} {x : Vec ℝ n}
    (hx : x ∈ B.toSet) (e : DynExpr 𝕋) : -- --- CONCL ---
    LevelSet.aux_reg p B e →
    ∀ (target : Interval (Vec 𝕋 1)) (cut : Interval (Vec 𝕋 n)),
      SyntaxTree.Dom.contains target (e.eval x (Fin.elim0 : Vec ℝ 0)) → x ∈ cut.toSet →
      ∃ r, LevelSet.step_backward p k steps B e target cut = some r
        ∧ x ∈ r.toSet := by -- --- PROOF ---
  induction e with
  -- a constant cuts nothing
  | zero | one | const c =>
    intro he target cut ht hc
    have hm := LevelSet.aux_meet ht (LevelSet.aux_range_contains he hx)
    refine ⟨cut, ?_, hc⟩
    simp only [LevelSet.step_backward, if_neg hm.2.2]
  | u j =>
    intro he
    simp [LevelSet.aux_reg, DynExpr.isRegularCheck] at he
  -- a variable: its side is met with the target
  | x i =>
    intro he target cut ht hc
    have hm := LevelSet.aux_meet ht (LevelSet.aux_range_contains he hx)
    have hi : i < n := by simpa [LevelSet.aux_reg, DynExpr.isRegularCheck] using he
    let t := Interval.intersection target (LevelSet.step_range p B (.x i))
    refine ⟨⟨Function.update cut.inf ⟨i, hi⟩ (maximum (t.inf 0) (cut.inf ⟨i, hi⟩)),
      Function.update cut.sup ⟨i, hi⟩ (minimum (t.sup 0) (cut.sup ⟨i, hi⟩))⟩,
      by simp only [LevelSet.step_backward, if_neg hm.2.2, dif_pos hi, t], fun j => ?_⟩
    have hv : (DynExpr.x i : DynExpr 𝕋).eval x (Fin.elim0 : Vec ℝ 0) = x ⟨i, hi⟩ := by
      simp [DynExpr.eval, hi]
    rw [hv] at hm
    change toReal (Function.update cut.inf ⟨i, hi⟩ _ j) ≤ x j
      ∧ x j ≤ toReal (Function.update cut.sup ⟨i, hi⟩ _ j)
    by_cases hj : j = ⟨i, hi⟩
    · subst hj
      simp only [Function.update_self, toReal_maximum, toReal_minimum]
      exact ⟨max_le hm.1.1 (hc _).1, le_min hm.1.2 (hc _).2⟩
    · simp only [Function.update_of_ne hj]
      exact hc j
  -- two operands: the funHan holds both values, one operand after the other
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    intro he target cut ht hc
    have hm := LevelSet.aux_meet ht (LevelSet.aux_range_contains he hx)
    have hab : LevelSet.aux_reg p B a
        ∧ LevelSet.aux_reg p B b := by
      simpa [LevelSet.aux_reg, DynExpr.isRegularCheck] using he
    have ha := LevelSet.aux_range_contains hab.1 hx
    have hb := LevelSet.aux_range_contains hab.2 hx
    first
      | have hf := SyntaxTree.funHanPlusFloat_sound (LevelSet.step_range p B a)
          (LevelSet.step_range p B b) _ _ hm.2.1 _ _ ha hb hm.1
      | have hf := SyntaxTree.funHanMinusFloat_sound (LevelSet.step_range p B a)
          (LevelSet.step_range p B b) _ _ hm.2.1 _ _ ha hb hm.1
      | have hf := SyntaxTree.funHanTimesFloat_sound (LevelSet.step_range p B a)
          (LevelSet.step_range p B b) _ _ hm.2.1 _ _ ha hb hm.1
    obtain ⟨r₁, h₁, hx₁⟩ := iha hab.1 _ cut hf.1 hc
    obtain ⟨r₂, h₂, hx₂⟩ := ihb hab.2 _ r₁ hf.2.1 hx₁
    exact ⟨r₂, by simp only [LevelSet.step_backward, if_neg hm.2.2, h₁, Option.bind_some, h₂],
      hx₂⟩
  -- a quotient: the numerator is the quotient times the divisor
  | div a b iha _ =>
    intro he target cut ht hc
    have hm := LevelSet.aux_meet ht (LevelSet.aux_range_contains he hx)
    have he' := he
    simp only [LevelSet.aux_reg, DynExpr.isRegularCheck, Bool.and_eq_true] at he'
    have ha := LevelSet.aux_range_contains he'.1.1 hx
    have hb := LevelSet.aux_range_contains he'.1.2 hx
    have h0 : b.eval x (Fin.elim0 : Vec ℝ 0) ≠ 0 := by
      have := (DynExpr.isRegularCheck_sound he).2 x hx Fin.elim0 fun i => i.elim0
      exact this.2.2
    have hq := SyntaxTree.contains_timesFloat hm.1 hb
    have hq' : (DynExpr.div a b).eval x (Fin.elim0 : Vec ℝ 0) * b.eval x (Fin.elim0 : Vec ℝ 0)
        = a.eval x (Fin.elim0 : Vec ℝ 0) := by
      simp only [DynExpr.eval, div_mul_cancel₀ _ h0]
    rw [hq'] at hq
    obtain ⟨r, hr, hxr⟩ := iha he'.1.1 _ cut (LevelSet.aux_meet ha hq).1 hc
    refine ⟨r, ?_, hxr⟩
    simp only [LevelSet.step_backward, if_neg hm.2.2, hr]
  -- a negation
  | neg a iha =>
    intro he target cut ht hc
    have hm := LevelSet.aux_meet ht (LevelSet.aux_range_contains he hx)
    have he' : LevelSet.aux_reg p B a := by
      simpa [LevelSet.aux_reg, DynExpr.isRegularCheck] using he
    have ha := LevelSet.aux_range_contains he' hx
    have hn : SyntaxTree.Dom.contains (Interval.uminus (Interval.intersection target
        (LevelSet.step_range p B (.neg a)))) (a.eval x (Fin.elim0 : Vec ℝ 0)) := by
      have h := hm.1
      simp only [DynExpr.eval] at h
      change toReal (-(Interval.intersection target (LevelSet.step_range p B (.neg a))).sup 0)
          ≤ _ ∧ _
          ≤ toReal (-(Interval.intersection target (LevelSet.step_range p B (.neg a))).inf 0)
      rw [toReal_neg', toReal_neg']
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    obtain ⟨r, hr, hxr⟩ := iha he' _ cut (LevelSet.aux_meet ha hn).1 hc
    refine ⟨r, ?_, hxr⟩
    simp only [LevelSet.step_backward, if_neg hm.2.2, hr]
  -- a positive integer power by the roots
  | pow a m iha =>
    intro he target cut ht hc
    have hm := LevelSet.aux_meet ht (LevelSet.aux_range_contains he hx)
    by_cases h0 : 0 < m
    · have he' := he
      simp only [LevelSet.aux_reg, DynExpr.isRegularCheck, Bool.and_eq_true] at he'
      have ha := LevelSet.aux_range_contains he'.1.1 hx
      have hv : SyntaxTree.Dom.contains (Interval.intersection target
          (LevelSet.step_range p B (.pow a m))) (a.eval x (Fin.elim0 : Vec ℝ 0) ^ m.toNat) := by
        simpa only [DynExpr.eval, if_pos h0.le] using hm.1
      obtain ⟨val, hval, hcv, _⟩ := SyntaxTree.funHanPowerFloat_sound steps m.toNat
        (LevelSet.step_range p B a) _ _ hm.2.1 _ ha hv
      obtain ⟨r, hr, hxr⟩ := iha he'.1.1 val cut hcv hc
      refine ⟨r, ?_, hxr⟩
      simp only [LevelSet.step_backward, if_neg hm.2.2, if_pos h0, hval, hr]
    · refine ⟨cut, ?_, hc⟩
      simp only [LevelSet.step_backward, if_neg hm.2.2, if_neg h0]
  -- the root, on an argument certified positive
  | sqrt a iha =>
    intro he target cut ht hc
    have hm := LevelSet.aux_meet ht (LevelSet.aux_range_contains he hx)
    have he' := he
    simp only [LevelSet.aux_reg, DynExpr.isRegularCheck, Bool.and_eq_true] at he'
    have ha := LevelSet.aux_range_contains he'.1.1 hx
    have hpos : 0 ≤ toReal ((LevelSet.step_range p B a).inf 0) := by
      have := toReal_lt_of_ltStrict he'.1.2
      rw [toReal_zero] at this
      exact this.le
    obtain ⟨val, hval, hcv, _⟩ := SyntaxTree.funHanSqrtFloat_sound (LevelSet.step_range p B a)
      _ hpos _ hm.2.1 _ ha hm.1
    obtain ⟨r, hr, hxr⟩ := iha he'.1.1 val cut hcv hc
    refine ⟨r, ?_, hxr⟩
    simp only [LevelSet.step_backward, if_neg hm.2.2, hval, hr]
  -- exp and log below the series' bound, else nothing is cut
  | exp a iha =>
    intro he target cut ht hc
    have hm := LevelSet.aux_meet ht (LevelSet.aux_range_contains he hx)
    have he' := he
    simp only [LevelSet.aux_reg, DynExpr.isRegularCheck, Bool.and_eq_true] at he'
    have ha := LevelSet.aux_range_contains he'.2 hx
    by_cases hs : LevelSet.step_small p (LevelSet.step_range p B (.exp a)) = true
    · have hv : toReal ((LevelSet.step_range p B (.exp a)).sup 0) ≤ 2 ^ p / 2 := by
        have h := hs
        simp only [LevelSet.step_small, decide_eq_true_eq] at h
        rw [← ToRat.toReal_toRat]
        simpa using (Rat.cast_le (K := ℝ)).mpr h
      obtain ⟨val, hval, hcv, _⟩ := SyntaxTree.funHanExpFloat_sound p k
        (LevelSet.step_range p B a) _ hv _ hm.2.1 _ ha hm.1
      obtain ⟨r, hr, hxr⟩ := iha he'.2 val cut hcv hc
      refine ⟨r, ?_, hxr⟩
      simp only [LevelSet.step_backward, if_neg hm.2.2, if_pos hs, hval, hr]
    · refine ⟨cut, ?_, hc⟩
      simp only [LevelSet.step_backward, if_neg hm.2.2, if_neg hs]
  -- the logarithm likewise, its argument certified positive
  | log a iha =>
    intro he target cut ht hc
    have hm := LevelSet.aux_meet ht (LevelSet.aux_range_contains he hx)
    have he' := he
    simp only [LevelSet.aux_reg, DynExpr.isRegularCheck, Bool.and_eq_true] at he'
    have ha := LevelSet.aux_range_contains he'.1 hx
    by_cases hs : LevelSet.step_small p (LevelSet.step_range p B (.log a)) = true
    -- the node's range within the series' bound
    · have hv : toReal ((LevelSet.step_range p B (.log a)).sup 0) ≤ 2 ^ p / 2 := by
        have h := hs
        simp only [LevelSet.step_small, decide_eq_true_eq] at h
        rw [← ToRat.toReal_toRat]
        simpa using (Rat.cast_le (K := ℝ)).mpr h
      have hpos : 0 < toReal ((LevelSet.step_range p B a).inf 0) := by
        have := toReal_lt_of_ltStrict he'.2
        rwa [toReal_zero] at this
      obtain ⟨val, hval, hcv, _⟩ := SyntaxTree.funHanLogFloat_sound p
        (LevelSet.step_range p B a) _ hpos hv _ hm.2.1 _ ha hm.1
      obtain ⟨r, hr, hxr⟩ := iha he'.1 val cut hcv hc
      refine ⟨r, ?_, hxr⟩
      simp only [LevelSet.step_backward, if_neg hm.2.2, if_pos hs, hval, hr]
    · refine ⟨cut, ?_, hc⟩
      simp only [LevelSet.step_backward, if_neg hm.2.2, if_neg hs]
  -- sin, cos and atan by their funHans, at any range
  | sin a iha =>
    intro he target cut ht hc
    have hm := LevelSet.aux_meet ht (LevelSet.aux_range_contains he hx)
    have he' : LevelSet.aux_reg p B a := by
      simpa [LevelSet.aux_reg, DynExpr.isRegularCheck] using he
    have ha := LevelSet.aux_range_contains he' hx
    obtain ⟨val, hval, hcv, _⟩ := SyntaxTree.funHanSinFloat_sound p k
      (LevelSet.step_range p B a) (LevelSet.step_range p B (.sin a)) _ hm.2.1 _ ha hm.1
    obtain ⟨r, hr, hxr⟩ := iha he' val cut hcv hc
    refine ⟨r, ?_, hxr⟩
    simp only [LevelSet.step_backward, if_neg hm.2.2, hval, hr]
  -- the cosine
  | cos a iha =>
    intro he target cut ht hc
    have hm := LevelSet.aux_meet ht (LevelSet.aux_range_contains he hx)
    have he' : LevelSet.aux_reg p B a := by
      simpa [LevelSet.aux_reg, DynExpr.isRegularCheck] using he
    have ha := LevelSet.aux_range_contains he' hx
    obtain ⟨val, hval, hcv, _⟩ := SyntaxTree.funHanCosFloat_sound p k
      (LevelSet.step_range p B a) (LevelSet.step_range p B (.cos a)) _ hm.2.1 _ ha hm.1
    obtain ⟨r, hr, hxr⟩ := iha he' val cut hcv hc
    refine ⟨r, ?_, hxr⟩
    simp only [LevelSet.step_backward, if_neg hm.2.2, hval, hr]
  -- the arctangent
  | atan a iha =>
    intro he target cut ht hc
    have hm := LevelSet.aux_meet ht (LevelSet.aux_range_contains he hx)
    have he' : LevelSet.aux_reg p B a := by
      simpa [LevelSet.aux_reg, DynExpr.isRegularCheck] using he
    have ha := LevelSet.aux_range_contains he' hx
    obtain ⟨val, hval, hcv, _⟩ := SyntaxTree.funHanAtanFloat_sound p k
      (LevelSet.step_range p B a) (LevelSet.step_range p B (.atan a)) _ hm.2.1 _ ha hm.1
    obtain ⟨r, hr, hxr⟩ := iha he' val cut hcv hc
    refine ⟨r, ?_, hxr⟩
    simp only [LevelSet.step_backward, if_neg hm.2.2, hval, hr]
  -- tan on the principal branch only
  | tan a iha =>
    intro he target cut ht hc
    have hm := LevelSet.aux_meet ht (LevelSet.aux_range_contains he hx)
    have he' := he
    simp only [LevelSet.aux_reg, DynExpr.isRegularCheck, Bool.and_eq_true] at he'
    have ha := LevelSet.aux_range_contains he'.1.1 hx
    by_cases hs : LevelSet.step_principal p k (LevelSet.step_range p B a) = true
    -- certified inside `(-π/2, π/2)`
    · have h := hs
      simp only [LevelSet.step_principal, Bool.and_eq_true] at h
      have h1 := toReal_lt_of_ltStrict h.1
      have h2 := toReal_lt_of_ltStrict h.2
      rw [toReal_neg, toReal_half] at h1
      rw [toReal_half] at h2
      have hπ := (SyntaxTree.piFloat_contains (𝕋 := 𝕋) p k).1
      obtain ⟨val, hval, hcv, _⟩ := SyntaxTree.funHanTanFloat_sound p k
        (LevelSet.step_range p B a) (LevelSet.step_range p B (.tan a)) (by linarith)
        (by linarith) _ hm.2.1 _ ha hm.1
      obtain ⟨r, hr, hxr⟩ := iha he'.1.1 val cut hcv hc
      refine ⟨r, ?_, hxr⟩
      simp only [LevelSet.step_backward, if_neg hm.2.2, if_pos hs, hval, hr]
    · refine ⟨cut, ?_, hc⟩
      simp only [LevelSet.step_backward, if_neg hm.2.2, if_neg hs]


/-- One constraint keeps every point at which it vanishes. -/
private theorem LevelSet.aux_contract {p k steps : ℕ} {f : DynExpr 𝕋}
    {B : Interval (Vec 𝕋 n)} {x : Vec ℝ n} (hx : x ∈ B.toSet)
    (hf : f.eval x (Fin.elim0 : Vec ℝ 0) = 0) : -- --- CONCL ---
    ∃ r, LevelSet.step_contract p k steps f B = some r ∧ x ∈ r.toSet := by -- --- PROOF ---
  unfold LevelSet.step_contract
  split
  · next he =>
    obtain ⟨r, hr, hxr⟩ : ∃ r, LevelSet.step_backward p k steps B f
        (Interval.point fun _ => zero) B = some r ∧ x ∈ r.toSet := by
      refine LevelSet.aux_backward hx f he _ B ?_ hx
      rw [hf]
      simp [Float.SyntaxTree.Dom.contains, Interval.point, toReal_zero]
    -- the cut, or the box it started from
    refine ⟨_, by rw [hr]; rfl, ?_⟩
    dsimp only
    split
    exacts [hxr, hx]
  · exact ⟨B, rfl, hx⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem LevelSet.tightenDomainFloat_outer (p k steps : ℕ) (fs : List (DynExpr 𝕋))
    (box : Interval (Vec 𝕋 n)) {x : Vec ℝ n} (hx : x ∈ box.toSet)
    (hf : ∀ f ∈ fs, f.eval x (Fin.elim0 : Vec ℝ 0) = 0) : -- --- CONCL ---
    ∃ r, LevelSet.tightenDomainFloat p k steps fs box = some r
      ∧ x ∈ r.toSet := by -- --- PROOF ---
  induction fs generalizing box with
  | nil => exact ⟨box, rfl, hx⟩
  | cons f fs ih =>
    obtain ⟨B, hB, hxB⟩ := LevelSet.aux_contract (p := p) (k := k) (steps := steps) hx
      (hf f (List.mem_cons_self))
    obtain ⟨r, hr, hxr⟩ := ih B hxB fun g hg => hf g (List.mem_cons_of_mem _ hg)
    refine ⟨r, ?_, hxr⟩
    unfold LevelSet.tightenDomainFloat at hr ⊢
    rw [List.foldlM_cons, hB]
    exact hr

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
