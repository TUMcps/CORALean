module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprIsRegularAt
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprIsRegularCheck
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEncloseFloatMemOfIsInDomain
public import CORALean.ContSet.Interval.Float.Theorems.TanIsSomeCosNeZero

@[expose] public section

/-!
# The run-time domain check is sound

A tree `DynExpr.isRegularCheck` accepts on a box is within the domain of its functions there, so
its box encloses its values, and it is smooth at every point of the box: the box of a divisor holds
the divisor's value and excludes `0`, so the value is not `0`, and likewise for the other partial
functions, by induction on the tree.

## Inputs
* `e` – tree
* `p` – tuning of the interval functions
* `X` – state box
* `U` – input box

## Hypotheses
* `h` – the check accepts the tree on the box

## Conclusion
* the tree is within its domain on the box, and smooth at every point of it
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- A box certified to exclude `0` holds no `0`. -/
private theorem aux_ne_zero {I : Interval (Vec 𝕋 1)} (h : step_excludesZero I = true) {y : ℝ}
    (hy : (fun _ => y : Vec ℝ 1) ∈ I.toSet) : y ≠ 0 := by
  have h0 : toReal (I.inf 0) ≤ y ∧ y ≤ toReal (I.sup 0) := hy 0
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · have := toReal_lt_of_ltStrict h; rw [toReal_zero] at this; linarith [h0.1]
  · have := toReal_lt_of_ltStrict h; rw [toReal_zero] at this; linarith [h0.2]

omit [SoundFloatArithmetic 𝕋] [ToRat 𝕋] in
/-- The same, as `Interval.rdivide_outer` asks it. -/
private theorem aux_excludes {I : Interval (Vec 𝕋 1)} (h : step_excludesZero I = true) :
    ∀ i, ltStrict FloatOps.zero (I.inf i) = true ∨ ltStrict (I.sup i) FloatOps.zero = true :=
  fun i => by rw [Subsingleton.elim i 0]; exact (Bool.or_eq_true _ _).mp h

/-- An integer that reads back exactly is stored exactly. -/
private theorem aux_exact {k : ℕ} (h : step_isExact 𝕋 k = true) :
    toReal (nsmulUp k (FloatOps.one : 𝕋)) = k := by
  rw [← ToRat.toReal_toRat, show ToRat.toRat (nsmulUp k (FloatOps.one : 𝕋)) = (k : ℚ) from
    beq_iff_eq.mp h]
  simp


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.isRegularCheck_sound {e : DynExpr 𝕋} {p : ℕ} {X : Interval (Vec 𝕋 n)}
    {U : Interval (Vec 𝕋 m)} (h : e.isRegularCheck p X U = true) : -- --- CONCL ---
    e.IsInDomain p X U
      ∧ ∀ x ∈ X.toSet, ∀ u ∈ U.toSet, e.IsRegularAt x u := by -- --- PROOF ---
  -- the lower end of an argument's box is positive, so is the argument
  have hpos : ∀ {a : DynExpr 𝕋}, a.IsInDomain p X U →
      ltStrict FloatOps.zero ((a.encloseFloat p X U).inf 0) = true →
      0 < toReal ((a.encloseFloat p X U).inf 0)
        ∧ ∀ x ∈ X.toSet, ∀ u ∈ U.toSet, 0 < a.eval x u := fun ha hl => by
    have hl' := toReal_lt_of_ltStrict hl
    rw [toReal_zero] at hl'
    exact ⟨hl', fun x hx u hu => lt_of_lt_of_le hl'
      (DynExpr.encloseFloat_mem_of_isInDomain ha hx hu 0).1⟩
  induction e with
  | zero | one | const _ => exact ⟨trivial, fun _ _ _ _ => trivial⟩
  | x i | u j => exact ⟨trivial, fun _ _ _ _ => by
    simpa [DynExpr.isRegularCheck, DynExpr.IsRegularAt] using h⟩
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    simp only [DynExpr.isRegularCheck, Bool.and_eq_true] at h
    exact ⟨⟨(iha h.1).1, (ihb h.2).1⟩, fun x hx u hu =>
      ⟨(iha h.1).2 x hx u hu, (ihb h.2).2 x hx u hu⟩⟩
  | neg a iha | sin a iha | cos a iha | atan a iha => exact iha h
  | exp a iha =>
    simp only [DynExpr.isRegularCheck, Bool.and_eq_true] at h
    exact ⟨⟨h.1, (iha h.2).1⟩, (iha h.2).2⟩
  -- the partial functions: the argument's box holds its value and lies in the domain
  | div a b iha ihb =>
    simp only [DynExpr.isRegularCheck, Bool.and_eq_true] at h
    obtain ⟨⟨ha, hb⟩, h0⟩ := h
    exact ⟨⟨(iha ha).1, (ihb hb).1, aux_excludes h0⟩, fun x hx u hu => ⟨(iha ha).2 x hx u hu,
      (ihb hb).2 x hx u hu, aux_ne_zero h0
        (DynExpr.encloseFloat_mem_of_isInDomain (ihb hb).1 hx hu)⟩⟩
  -- the root and the logarithm of a positive argument
  | sqrt a iha =>
    simp only [DynExpr.isRegularCheck, Bool.and_eq_true] at h
    obtain ⟨⟨ha, hl⟩, h2⟩ := h
    exact ⟨(iha ha).1, fun x hx u hu => ⟨(iha ha).2 x hx u hu, (hpos (iha ha).1 hl).2 x hx u hu,
      by simpa using aux_exact h2⟩⟩
  | log a iha =>
    simp only [DynExpr.isRegularCheck, Bool.and_eq_true] at h
    obtain ⟨ha, hl⟩ := h
    exact ⟨⟨(iha ha).1, (hpos (iha ha).1 hl).1⟩, fun x hx u hu =>
      ⟨(iha ha).2 x hx u hu, (hpos (iha ha).1 hl).2 x hx u hu⟩⟩
  | tan a iha =>
    simp only [DynExpr.isRegularCheck, Bool.and_eq_true] at h
    obtain ⟨⟨ha, h1⟩, h2⟩ := h
    refine ⟨⟨(iha ha).1, h1, h2⟩, fun x hx u hu => ⟨(iha ha).2 x hx u hu, ?_⟩⟩
    have hv := DynExpr.encloseFloat_mem_of_isInDomain (iha ha).1 hx hu 0
    exact Interval.cos_ne_zero_of_isSome_tan h1 hv.1 hv.2
  -- a negative power: the positive power's box excludes `0`, so the base is not `0`
  | pow a k iha =>
    simp only [DynExpr.isRegularCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hc⟩, hk⟩ := h
    refine ⟨⟨(iha ha).1, hk.imp_right aux_excludes⟩, fun x hx u hu =>
      ⟨(iha ha).2 x hx u hu, (le_or_gt 0 k).imp_right fun hneg hz => ?_, aux_exact hc⟩⟩
    refine aux_ne_zero (hk.resolve_left (not_le.mpr hneg)) (Interval.power_outer _ (-k).toNat
      ⟨_, DynExpr.encloseFloat_mem_of_isInDomain (iha ha).1 hx hu, rfl⟩) ?_
    simp only [hz]
    exact zero_pow (by omega)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
